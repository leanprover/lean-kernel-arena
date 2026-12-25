#!/usr/bin/env python3
"""Merge routine checker update pull requests into master.

Run by .github/workflows/merge-checker-bumps.yml. Looks at all open pull
requests against master whose CI passed on their head commit and that have
not been updated for an hour. Of these, the checker updates (that only
modify existing files checkers/<name>.yaml) are merged if

  * no reviewer currently requests changes,
  * in each of these, only the fields `version`, `description`, `rev` and
    `ref` change (compared as parsed YAML), with `rev` a full commit hash,
  * its author is the GitHub user that owns the repository in the checker's
    `url`, or that added the checker file (see `adder`), and
  * master did not change these files since the pull request branched off.

All qualifying pull requests go into a single octopus merge commit that is
pushed to master. Checker updates that passed CI and are old enough, but do
not qualify, get the label `needs-manual-merge`; other pull requests are left
alone.

Everything from the pull requests (titles, file names and contents, logins)
is untrusted. It is validated before use and only ever passed to git as
separate arguments (no shell is involved anywhere).

The push uses the SSH deploy key in MERGE_BOT_SSH_KEY, which may bypass the
ruleset of master (a new merge commit lacks its required check, and GitHub
Actions cannot be a bypass actor). Unlike a push with GITHUB_TOKEN, this push
starts the build of master.

Environment: GITHUB_TOKEN, GITHUB_REPOSITORY, MERGE_BOT_SSH_KEY; DRY_RUN
(non-empty: only report, change nothing); GITHUB_STEP_SUMMARY (optional).
"""

import datetime
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request

import yaml

BASE_BRANCH = "master"
LABEL = "needs-manual-merge"
LABEL_COLOR = "d93f0b"
LABEL_DESCRIPTION = "CI passed, but not a routine checker update the bot may merge"
MIN_AGE = datetime.timedelta(hours=1)
# The check that the master ruleset requires
REQUIRED_CHECK = "Build and deploy site"
# Published at https://docs.github.com/en/authentication/keeping-your-account-and-data-secure/githubs-ssh-key-fingerprints
GITHUB_HOST_KEY = "github.com ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIOMqqnkVzrm0SdG6UOoqKLsabgH5C9okWi0dh2l9GKJl"
# Fields of a checker file that a routine update may change
MUTABLE_FIELDS = frozenset({"version", "description", "rev", "ref"})
MAX_FILE_SIZE = 64 * 1024
MAX_PRS_PER_MERGE = 30
BOT_NAME = "github-actions[bot]"
BOT_EMAIL = "41898282+github-actions[bot]@users.noreply.github.com"

SHA_RE = re.compile(r"[0-9a-f]{40}")
CHECKER_PATH_RE = re.compile(r"checkers/[A-Za-z0-9][A-Za-z0-9._-]*\.yaml")
REPO_RE = re.compile(r"[A-Za-z0-9-]+/[A-Za-z0-9._-]+")
LOGIN_RE = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})")
GITHUB_URL_RE = re.compile(
    r"https://github\.com/([A-Za-z0-9](?:[A-Za-z0-9-]{0,38}))/[A-Za-z0-9._-]+?(?:\.git)?/?"
)
REF_RE = re.compile(r"[A-Za-z0-9._][A-Za-z0-9._/+-]{0,199}")


class Disqualified(Exception):
    """The pull request is not a routine checker update."""


class NotABump(Exception):
    """The pull request does more than modify existing checker files, so it
    is no checker update at all; no label."""


class Deferred(Exception):
    """Not merged in this run, but may be in a later one; no label."""


# --------------------------------------------------------------------------
# GitHub API


def env(name: str) -> str:
    value = os.environ.get(name, "")
    if not value:
        sys.exit(f"error: {name} is not set")
    return value


TOKEN = env("GITHUB_TOKEN")
REPO = env("GITHUB_REPOSITORY")
if not REPO_RE.fullmatch(REPO):
    sys.exit(f"error: unexpected GITHUB_REPOSITORY {REPO!r}")
OWNER, NAME = REPO.split("/")
DRY_RUN = bool(os.environ.get("DRY_RUN"))


def api(method: str, path: str, body=None, ok_404: bool = False):
    """Call the GitHub REST API; path is relative to https://api.github.com."""
    assert path.startswith("/")
    data = None if body is None else json.dumps(body).encode()
    request = urllib.request.Request(
        "https://api.github.com" + path,
        data=data,
        method=method,
        headers={
            "Authorization": f"Bearer {TOKEN}",
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "lean-kernel-arena-merge-bot",
            **({"Content-Type": "application/json"} if data is not None else {}),
        },
    )
    try:
        with urllib.request.urlopen(request, timeout=60) as response:
            raw = response.read()
    except urllib.error.HTTPError as e:
        if ok_404 and e.code == 404:
            return None
        detail = e.read()[:2000].decode(errors="replace")
        raise RuntimeError(f"{method} {path} failed: {e.code} {detail}") from None
    return json.loads(raw) if raw else None


def graphql(query: str, variables: dict) -> dict:
    result = api("POST", "/graphql", {"query": query, "variables": variables})
    if not isinstance(result, dict) or result.get("errors") or "data" not in result:
        raise RuntimeError(f"GraphQL query failed: {json.dumps(result)[:2000]}")
    return result["data"]


PR_QUERY = """
query($owner: String!, $name: String!, $base: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, baseRefName: $base, first: 50, after: $cursor,
                 orderBy: {field: CREATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number
        title
        isDraft
        updatedAt
        baseRefName
        headRefOid
        reviewDecision
        author { __typename login }
        labels(first: 100) { nodes { name } }
        latestReviews(first: 100) {
          pageInfo { hasNextPage }
          nodes { state author { login } }
        }
        commits(last: 1) {
          nodes {
            commit {
              oid
              statusCheckRollup {
                state
                contexts(first: 100) {
                  pageInfo { hasNextPage }
                  nodes {
                    __typename
                    ... on CheckRun { name status conclusion }
                    ... on StatusContext { context state }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}
"""


def open_pull_requests() -> list[dict]:
    prs, cursor = [], None
    while True:
        data = graphql(
            PR_QUERY, {"owner": OWNER, "name": NAME, "base": BASE_BRANCH, "cursor": cursor}
        )
        page = data["repository"]["pullRequests"]
        prs.extend(page["nodes"])
        if not page["pageInfo"]["hasNextPage"]:
            return prs
        cursor = page["pageInfo"]["endCursor"]


def ci_passed(pr: dict) -> bool:
    """Whether every check on the head commit passed, including REQUIRED_CHECK."""
    commits = pr["commits"]["nodes"]
    if len(commits) != 1 or commits[0]["commit"]["oid"] != pr["headRefOid"]:
        return False
    rollup = commits[0]["commit"]["statusCheckRollup"]
    if not rollup or rollup["state"] != "SUCCESS":
        return False
    contexts = rollup["contexts"]
    if contexts["pageInfo"]["hasNextPage"]:
        return False  # cannot see all of them, so do not trust the rollup
    required_seen = False
    for c in contexts["nodes"]:
        if c["__typename"] == "CheckRun":
            if c["status"] != "COMPLETED" or c["conclusion"] not in ("SUCCESS", "SKIPPED", "NEUTRAL"):
                return False
            if c["name"] == REQUIRED_CHECK and c["conclusion"] == "SUCCESS":
                required_seen = True
        elif c["__typename"] == "StatusContext":
            if c["state"] != "SUCCESS":
                return False
        else:
            return False
    return required_seen


def old_enough(pr: dict, now: datetime.datetime) -> bool:
    updated = datetime.datetime.fromisoformat(pr["updatedAt"].replace("Z", "+00:00"))
    return now - updated >= MIN_AGE


def ensure_label() -> None:
    if api("GET", f"/repos/{REPO}/labels/{LABEL}", ok_404=True) is None:
        api(
            "POST",
            f"/repos/{REPO}/labels",
            {"name": LABEL, "color": LABEL_COLOR, "description": LABEL_DESCRIPTION},
        )


def add_label(number: int) -> None:
    api("POST", f"/repos/{REPO}/issues/{number}/labels", {"labels": [LABEL]})




# --------------------------------------------------------------------------
# git (always argument lists, never a shell)

GIT = ["git", "-c", "core.hooksPath=/dev/null", "-c", "advice.detachedHead=false"]


def git(*args: str, binary: bool = False, check: bool = True) -> subprocess.CompletedProcess:
    for a in args:
        assert isinstance(a, str) and "\0" not in a
    result = subprocess.run(
        [*GIT, *args],
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=not binary,
        env={**os.environ, "GIT_TERMINAL_PROMPT": "0"},
    )
    if check and result.returncode != 0:
        stderr = result.stderr if isinstance(result.stderr, str) else result.stderr.decode(errors="replace")
        command = next((a for a in args if not a.startswith("-") and "=" not in a), "")
        raise RuntimeError(f"git {command} failed ({result.returncode}): {stderr[:2000]}")
    return result


def rev_parse(rev: str) -> str:
    sha = git("rev-parse", "--verify", "--end-of-options", rev + "^{commit}").stdout.strip()
    if not SHA_RE.fullmatch(sha):
        raise RuntimeError(f"unexpected output of git rev-parse: {sha!r}")
    return sha


def blob(commit: str, path: str) -> bytes | None:
    """Content of path at commit, or None if it does not exist there."""
    assert SHA_RE.fullmatch(commit) and CHECKER_PATH_RE.fullmatch(path)
    spec = f"{commit}:{path}"
    if git("cat-file", "-e", spec, check=False).returncode != 0:
        return None
    if git("cat-file", "-t", spec).stdout.strip() != "blob":
        raise Disqualified(f"{path} is not a regular file")
    size = int(git("cat-file", "-s", spec).stdout.strip())
    if size > MAX_FILE_SIZE:
        raise Disqualified(f"{path} is larger than {MAX_FILE_SIZE} bytes")
    return git("cat-file", "blob", spec, binary=True).stdout


def changed_files(old: str, new: str) -> list[tuple[str, str, str, str]]:
    """(old mode, new mode, status, path) of each file changed from old to new."""
    out = git(
        "diff-tree", "-r", "-z", "--no-renames", "--no-ext-diff", "--no-textconv", old, new,
        binary=True,
    ).stdout
    fields = out.split(b"\0")
    if fields and fields[-1] == b"":
        fields.pop()
    if len(fields) % 2:
        raise RuntimeError("unexpected output of git diff-tree")
    result = []
    for meta, path in zip(fields[0::2], fields[1::2]):
        parts = meta.decode("ascii").lstrip(":").split(" ")
        if len(parts) != 5:
            raise RuntimeError("unexpected output of git diff-tree")
        old_mode, new_mode, _, _, status = parts
        result.append((old_mode, new_mode, status, path.decode("utf-8", errors="replace")))
    return result


# --------------------------------------------------------------------------
# The rules


def parse_checker(content: bytes, what: str) -> dict:
    try:
        data = yaml.safe_load(content.decode("utf-8"))
    except (UnicodeDecodeError, yaml.YAMLError) as e:
        raise Disqualified(f"{what} does not parse: {type(e).__name__}")
    if not isinstance(data, dict):
        raise Disqualified(f"{what} is not a mapping")
    return data


def repo_owner(url) -> str:
    if not isinstance(url, str):
        raise Disqualified("checker has no url")
    m = GITHUB_URL_RE.fullmatch(url)
    if not m:
        raise Disqualified("checker url is not a GitHub repository")
    return m.group(1)


def check_checker_file(path: str, merge_base: str, master: str, head: str, author: str) -> None:
    old = blob(merge_base, path)
    new = blob(head, path)
    if old is None or new is None:
        raise Disqualified(f"{path} is added or removed")
    if blob(master, path) != old:
        raise Disqualified(f"{path} changed on {BASE_BRANCH} since the pull request branched off")

    old_data = parse_checker(old, f"{path} (before)")
    new_data = parse_checker(new, path)
    for key in sorted((old_data.keys() | new_data.keys()) - MUTABLE_FIELDS, key=str):
        if key not in old_data or key not in new_data or old_data[key] != new_data[key]:
            raise Disqualified(f"{path} changes field `{key}`")

    rev = new_data.get("rev")
    if not isinstance(rev, str) or not SHA_RE.fullmatch(rev):
        raise Disqualified(f"{path}: `rev` is not a full commit hash")
    ref = new_data.get("ref")
    if ref is not None and not (isinstance(ref, str) and REF_RE.fullmatch(ref)):
        raise Disqualified(f"{path}: unexpected `ref`")
    version = new_data.get("version")
    if version is not None and not (isinstance(version, (str, int, float)) and len(str(version)) <= 100):
        raise Disqualified(f"{path}: unexpected `version`")
    description = new_data.get("description")
    if description is not None and not isinstance(description, str):
        raise Disqualified(f"{path}: unexpected `description`")

    # Both before and after (they are equal), the repository of the checker
    if repo_owner(new_data.get("url")).lower() == author.lower():
        return
    if (adder(master, path) or "").lower() == author.lower():
        return
    raise Disqualified(f"author neither owns the repository of nor added {path}")


_adders: dict[str, str | None] = {}


def adder(master: str, path: str) -> str | None:
    """The GitHub user that added path, as it is now on master (the latest
    commit adding it): the author of the pull request merged as that commit,
    or else (if it was pushed directly) the user GitHub links to the
    commit's author."""
    assert SHA_RE.fullmatch(master) and CHECKER_PATH_RE.fullmatch(path)
    if path in _adders:
        return _adders[path]
    out = git(
        "log", "--diff-filter=A", "--no-renames", "--format=%H", "-n", "1", master, "--", path
    ).stdout.strip()
    login = None
    if SHA_RE.fullmatch(out):
        pulls = api("GET", f"/repos/{REPO}/commits/{out}/pulls") or []
        for pr in pulls:
            if (
                isinstance(pr, dict)
                and pr.get("merge_commit_sha") == out
                and pr.get("merged_at")
                and (pr.get("base") or {}).get("ref") == BASE_BRANCH
            ):
                user = pr.get("user") or {}
                if user.get("type") == "User":
                    login = user.get("login")
                break
        else:
            commit = api("GET", f"/repos/{REPO}/commits/{out}") or {}
            user = commit.get("author") or {}
            if user.get("type") == "User":
                login = user.get("login")
    if not (isinstance(login, str) and LOGIN_RE.fullmatch(login)):
        login = None
    _adders[path] = login
    return login


def evaluate(pr: dict, master: str) -> tuple[str, list[str]]:
    """Validate pr; return its head commit and the files it changes."""
    if pr["baseRefName"] != BASE_BRANCH:
        raise NotABump(f"not against {BASE_BRANCH}")
    head = pr["headRefOid"]
    if not isinstance(head, str) or not SHA_RE.fullmatch(head):
        raise RuntimeError(f"unexpected head of #{pr['number']}: {head!r}")
    number = pr["number"]
    git("fetch", "--quiet", "--no-tags", "origin", f"+refs/pull/{number}/head:refs/merge-bot/pr-{number}")
    if rev_parse(f"refs/merge-bot/pr-{number}") != head:
        raise Deferred("head moved while looking at it")

    # First, whether it is a checker update at all
    bases = git("merge-base", "--all", master, head).stdout.split()
    if len(bases) != 1 or not SHA_RE.fullmatch(bases[0]):
        raise NotABump("no unique merge base")
    merge_base = bases[0]
    changes = changed_files(merge_base, head)
    if not changes:
        raise NotABump("changes nothing")
    paths = []
    for old_mode, new_mode, status, path in changes:
        if not CHECKER_PATH_RE.fullmatch(path):
            raise NotABump("changes files other than checkers/*.yaml")
        if status != "M" or old_mode != "100644" or new_mode != "100644":
            raise NotABump(f"adds, removes or changes the mode of {path}")
        paths.append(path)

    # Then, whether it is one the bot may merge
    author = pr["author"] or {}
    login = author.get("login") or ""
    if author.get("__typename") != "User" or not LOGIN_RE.fullmatch(login):
        raise Disqualified("author is not a user")
    if pr["reviewDecision"] == "CHANGES_REQUESTED":
        raise Disqualified("changes requested")
    reviews = pr["latestReviews"]
    if reviews["pageInfo"]["hasNextPage"]:
        raise Disqualified("too many reviews")
    if any(r["state"] == "CHANGES_REQUESTED" for r in reviews["nodes"]):
        raise Disqualified("changes requested")
    for path in paths:
        check_checker_file(path, merge_base, master, head, login)
    return head, paths


def clean_title(title: str) -> str:
    title = re.sub(r"[\x00-\x1f\x7f]", " ", title or "").strip()
    return title[:150] or "(no title)"


def push(commit: str) -> None:
    """Push commit to master with the deploy key; not forced, so this fails if
    master moved in the meantime."""
    key = os.environ.get("MERGE_BOT_SSH_KEY", "")
    if "PRIVATE KEY-----" not in key:
        raise RuntimeError("MERGE_BOT_SSH_KEY is not set")
    with tempfile.TemporaryDirectory() as tmp:
        key_file = os.path.join(tmp, "key")
        hosts_file = os.path.join(tmp, "known_hosts")
        fd = os.open(key_file, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(fd, "w") as f:
            f.write(key.strip() + "\n")
        with open(hosts_file, "w") as f:
            f.write(GITHUB_HOST_KEY + "\n")
        # git runs this through a shell, but it only contains our own paths
        ssh = shlex.join([
            "ssh", "-F", "/dev/null", "-i", key_file, "-o", "IdentitiesOnly=yes",
            "-o", "StrictHostKeyChecking=yes", "-o", f"UserKnownHostsFile={hosts_file}",
        ])
        git(
            "-c", f"core.sshCommand={ssh}",
            "push", "--quiet", f"git@github.com:{REPO}.git", f"{commit}:refs/heads/{BASE_BRANCH}",
        )


def merge_and_push(master: str, merges: list[tuple[dict, str, list[str]]]) -> str:
    merges = sorted(merges, key=lambda m: m[0]["number"])
    numbers = ", ".join(f"#{pr['number']}" for pr, _, _ in merges)
    lines = [f"Merge checker updates {numbers}", ""]
    lines += [f"* #{pr['number']}: {clean_title(pr['title'])} (by {pr['author']['login']})" for pr, _, _ in merges]
    lines += ["", "Merged by .github/workflows/merge-checker-bumps.yml: each of these only",
              "updates version, description and source pins of checkers owned by",
              "its author, passed CI and was unchanged for an hour."]
    message = "\n".join(lines) + "\n"

    git("checkout", "--quiet", "--detach", master)
    heads = [head for _, head, _ in merges]
    assert all(SHA_RE.fullmatch(h) for h in heads)
    result = git(
        "-c", f"user.name={BOT_NAME}", "-c", f"user.email={BOT_EMAIL}",
        "merge", "--no-ff", "--no-edit", "--quiet", "-m", message, *heads,
        check=False,
    )
    if result.returncode != 0:
        git("merge", "--abort", check=False)
        raise RuntimeError(f"merge failed:\n{result.stdout}\n{result.stderr}")

    # Check the result: the expected parents, and the tree of master with
    # exactly the files of the pull requests replaced by their versions
    merge = rev_parse("HEAD")
    parents = git("rev-list", "--parents", "-n", "1", merge).stdout.split()[1:]
    if parents != [master, *heads]:
        raise RuntimeError(f"unexpected parents of the merge: {parents}")
    expected = {path: head for _, head, paths in merges for path in paths}
    actual = changed_files(master, merge)
    if sorted(p for *_, p in actual) != sorted(expected):
        raise RuntimeError("the merge changes other files than expected")
    for path, head in expected.items():
        if blob(merge, path) != blob(head, path):
            raise RuntimeError(f"{path} in the merge differs from the pull request")

    push(merge)
    return merge


# --------------------------------------------------------------------------


def main() -> None:
    now = datetime.datetime.now(datetime.timezone.utc)
    git("fetch", "--quiet", "--no-tags", "origin", f"+refs/heads/{BASE_BRANCH}:refs/remotes/origin/{BASE_BRANCH}")
    master = rev_parse(f"refs/remotes/origin/{BASE_BRANCH}")

    summary = []
    to_merge: list[tuple[dict, str, list[str]]] = []
    to_label: list[int] = []
    claimed: set[str] = set()

    for pr in open_pull_requests():
        number = pr["number"]
        if not isinstance(number, int):
            raise RuntimeError(f"unexpected pull request number {number!r}")
        if pr["isDraft"] or not ci_passed(pr) or not old_enough(pr, now):
            continue
        labelled = any(label["name"] == LABEL for label in pr["labels"]["nodes"])
        try:
            head, paths = evaluate(pr, master)
            if claimed.intersection(paths):
                raise Deferred("touches the same checker as an earlier pull request")
            if len(to_merge) >= MAX_PRS_PER_MERGE:
                raise Deferred("too many pull requests for one merge")
        except Disqualified as e:
            summary.append(f"#{number}: needs manual merge: {e}")
            if not labelled:
                to_label.append(number)
            continue
        except NotABump as e:
            summary.append(f"#{number}: not a checker update: {e}")
            continue
        except Deferred as e:
            summary.append(f"#{number}: deferred: {e}")
            continue
        claimed.update(paths)
        to_merge.append((pr, head, paths))
        summary.append(f"#{number}: merging {head[:12]} ({', '.join(paths)})")

    if DRY_RUN:
        summary.append("Dry run: no labels added, nothing merged.")
    else:
        if to_label:
            ensure_label()
            for number in to_label:
                add_label(number)
        if to_merge:
            merge = merge_and_push(master, to_merge)
            summary.append(f"Pushed {merge} to {BASE_BRANCH}.")
        else:
            summary.append("Nothing to merge.")

    text = "\n".join(summary)
    print(text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write("## Checker updates\n\n" + "".join(f"* {line}\n" for line in summary))


if __name__ == "__main__":
    main()
