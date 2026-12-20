#!/usr/bin/env python3
"""Insert the navigation bar between rounds into the pages about to be deployed.

The main page of every round gets a slim bar above its title that lists the
round in progress and all closed rounds, with the round of that page marked.
Subpages (checkers, tests, runs, the tutorial) are left alone: they are
reached from, and link back to, the main page of their round.

Like the analytics snippet (see add-analytics.py) this is deliberately not
part of the templates. A closed round is a frozen artifact, archived as a
tarball and cited by DOI, and the list of rounds goes stale the moment the
next round closes. So the built site carries no list of rounds; instead it is
added here, to the live site and to all archived rounds alike, which then
always link to every round there is, including those that did not exist yet
when they were closed.

The pages it goes into, below <directory>:
  index.html                the round in progress
  round/index.html          the round index
  round/<name>/index.html   the closed round <name>
Links are relative, so that the result can also be browsed locally.

Usage: add-round-nav.py <directory>
"""

import html
import os
import re
import sys
from pathlib import Path

MARKER = "lka-rounds-nav"

STYLE = """<style id="lka-rounds-nav-style">
.lka-rounds-nav {
  /* Sizes in px: chota scales rem down to 10px */
  font: 13px/1.5 -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
  background: #f6f7f9;
  border-bottom: 1px solid #e3e5e8;
  color: #5f6670;
}
/* Width and side padding come from chota's .container, as on the page below */
.lka-rounds-nav .lka-inner {
  padding-top: 5px;
  padding-bottom: 5px;
  display: flex;
  align-items: center;
  gap: 4px;
  overflow-x: auto;
  white-space: nowrap;
}
.lka-rounds-nav a {
  color: inherit;
  text-decoration: none;
  padding: 1px 9px;
  border: 1px solid transparent;
  border-radius: 999px;
}
.lka-rounds-nav a:hover {
  color: #1f2328;
  background: #eceef1;
}
.lka-rounds-nav .lka-label {
  font-weight: 600;
  margin-right: 4px;
  padding-left: 0;
}
.lka-rounds-nav .lka-label:hover {
  background: none;
  text-decoration: underline;
}
.lka-rounds-nav .lka-current,
.lka-rounds-nav .lka-current:hover {
  color: #1f2328;
  background: #fff;
  border-color: #d0d4d9;
  font-weight: 600;
}
.lka-rounds-nav .lka-label.lka-current {
  background: none;
  border-color: transparent;
  text-decoration: underline;
  text-underline-offset: 3px;
}
@media print {
  .lka-rounds-nav { display: none; }
}
</style>
"""


def nav_html(page: Path, root: Path, rounds: list[str], current: str | None) -> str:
    def href(target: str) -> str:
        rel = os.path.relpath(root / target, page.parent)
        return "./" if rel == "." else rel + "/"

    def link(target: str, text: str, is_current: bool, cls: str = "",
             title: str | None = None) -> str:
        classes = " ".join(c for c in (cls, "lka-current" if is_current else "") if c)
        attrs = f' class="{classes}"' if classes else ""
        if is_current:
            attrs += ' aria-current="true"'
        if title:
            attrs += f' title="{html.escape(title)}"'
        return f'<a href="{html.escape(href(target))}"{attrs}>{text}</a>'

    items = [
        link("round", "Rounds", current is None, "lka-label",
             "All rounds, with downloads and citations"),
        link(".", "In progress", current == "",
             title="The round in progress, updated continuously"),
    ]
    for name in rounds:
        items.append(link(f"round/{name}", html.escape(name), current == name,
                          title=f"Round {name} (closed)"))
    return (f'<nav class="{MARKER}" aria-label="Rounds"><div class="container lka-inner">'
            + "".join(items) + "</div></nav>\n")


BODY_RE = re.compile(r"<body\b[^>]*>", re.IGNORECASE)


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        sys.exit(__doc__)
    root = Path(argv[1])
    if not root.is_dir():
        sys.exit(f"Not a directory: {root}")

    # Newest first; round names are YYYY-MM and sort chronologically
    round_dir = root / "round"
    rounds = sorted((d.name for d in round_dir.iterdir()
                     if d.is_dir() and (d / "results.json").exists()),
                    reverse=True) if round_dir.is_dir() else []

    # Each page with the round it belongs to: a round name, "" for the round
    # in progress, or None for the round index
    pages: list[tuple[Path, str | None]] = [(root / "index.html", "")]
    if round_dir.is_dir():
        pages.append((round_dir / "index.html", None))
    pages += [(round_dir / name / "index.html", name) for name in rounds]

    for page, current in pages:
        text = page.read_text(errors="surrogateescape")
        body = BODY_RE.search(text)
        if MARKER in text:
            sys.exit(f"{page} already has the round navigation")
        if "</head>" not in text or not body:
            sys.exit(f"{page} has no <body> or no </head>")
        nav = nav_html(page, root, rounds, current)
        text = text[:body.end()] + "\n" + nav + text[body.end():]
        text = text.replace("</head>", STYLE + "</head>", 1)
        page.write_text(text, errors="surrogateescape")

    print(f"Inserted the round navigation ({len(rounds)} closed rounds) "
          f"into {len(pages)} pages below {root}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
