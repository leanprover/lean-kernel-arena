#!/usr/bin/env python3
# /// script
# dependencies = [
#     "jinja2>=3.1.6",
#     "jsonschema>=4.26.0",
#     "markdown>=3.10",
#     "pyyaml>=6.0.3",
# ]
# ///
"""Lean Kernel Arena - Tool for managing Lean kernel tests and checkers."""

import argparse
import datetime
import filecmp
import fnmatch
import hashlib
import json
import math
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

import yaml
import jsonschema
import markdown
from jinja2 import Environment, FileSystemLoader, select_autoescape
import shlex


def _configure_stdout_stderr_unbuffered() -> None:
    """Best-effort: make stdout/stderr write through immediately.

    This avoids relying on per-call `print(..., flush=True)`.
    """
    for stream_name in ("stdout", "stderr"):
        stream = getattr(sys, stream_name, None)
        if stream is None:
            continue
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            try:
                reconfigure(line_buffering=True, write_through=True)
            except Exception:
                pass


_configure_stdout_stderr_unbuffered()

# Global verbose flag
VERBOSE = False

# Tests with .ndjson files larger than this are excluded from the downloadable
# test tarball.
TEST_SIZE_LIMIT = 10 * 1024 * 1024

# Part of the cache key of every cached test export (see `test_cache_key`).
# Bump it to invalidate all cached exports, e.g. when lean4export or the way
# tests are exported changes.
TEST_CACHE_VERSION = 1

# Part of the source hash of every checker and test (see `source_hash`), which
# CI uses to decide whether an earlier result can be reused. Bump it to
# invalidate all earlier results, e.g. when the way checkers are run or their
# results are measured changes.
RESULTS_VERSION = 3

# The canonical location of the published site. Used for the "other rounds"
# link, which has to be absolute: archived rounds are served from
# /round/<name>/ and are also distributed as standalone tarballs, so a
# relative link back to the round index would not survive both.
SITE_URL = "https://arena.lean-lang.org"
ROUNDS_URL = f"{SITE_URL}/round/"

# The GitHub repository, used for links to releases and source files.
REPO_URL = "https://github.com/leanprover/lean-kernel-arena"

# Implementation languages a checker can declare (`language` in its YAML; the
# schema lists the same keys), with their display name and the logo file in
# templates/static/lang/.
LANGUAGES = {
    "aver": ("Aver", "aver.svg"),
    "cobol": ("COBOL", "cobol.svg"),
    # Alien logo by Conrad Barski, public domain: https://www.lisperati.com/logo.html
    "common-lisp": ("Common Lisp", "common-lisp.png"),
    "cpp": ("C++", "cpp.svg"),
    "csharp": ("C#", "csharp.svg"),
    "fortran": ("Fortran", "fortran.svg"),
    "haskell": ("Haskell", "haskell.svg"),
    "java": ("Java", "java.svg"),
    "julia": ("Julia", "julia.svg"),
    "lean": ("Lean", "lean.svg"),
    "ocaml": ("OCaml", "ocaml.svg"),
    "python": ("Python", "python.svg"),
    "rust": ("Rust", "rust.svg"),
    "sed": ("sed", "sed.svg"),
    "solidity": ("Solidity", "solidity.svg"),
    "tex": ("TeX", "tex.svg"),
    "vow": ("Vow", "vow.png"),
    "x86": ("x86-64 assembly", "x86.svg"),
}

# A round named "2026-10" is released as the tag "round-2026-10" and served
# from "/round/2026-10/".
ROUND_TAG_PREFIX = "round-"

# Timing/measurement utilities


def get_project_root() -> Path:
    """Get the project root directory."""
    return Path(__file__).parent.resolve()


def load_schema(schema_name: str) -> dict:
    """Load a JSON schema file."""
    schema_file = get_project_root() / "schemas" / f"{schema_name}.json"
    if not schema_file.exists():
        raise FileNotFoundError(f"Schema file not found: {schema_file}")
    with open(schema_file, "r") as f:
        return json.load(f)


def validate_yaml_data(data: dict, schema_name: str, file_path: Path) -> None:
    """Validate YAML data against a schema."""
    try:
        schema = load_schema(schema_name)
        jsonschema.validate(data, schema)
    except jsonschema.ValidationError as e:
        # Format a helpful error message
        error_path = " -> ".join(str(p) for p in e.absolute_path) if e.absolute_path else "root"
        print(f"Schema validation error in {file_path}:")
        print(f"  Path: {error_path}")
        print(f"  Error: {e.message}")
        if e.validator_value:
            print(f"  Expected: {e.validator_value}")
        if hasattr(e, 'instance') and e.instance is not None:
            print(f"  Found: {e.instance}")
        sys.exit(1)
    except FileNotFoundError as e:
        print(f"Error: {e}")
        sys.exit(1)


def _three_digits(value: float) -> str:
    """Format a non-negative number with three significant digits, e.g. 1.23, 12.3, 123, 1234."""
    if value == 0:
        return "0"
    decimals = max(0, 2 - math.floor(math.log10(value)))
    return f"{value:.{decimals}f}"


def format_duration(seconds: float) -> str:
    """Format a duration in seconds to a human-readable string.

    Values have three significant digits, and stay in a unit until they reach
    100 of it (ms below 1 s), so that no precision is lost at a unit switch:
    850 ms, 1.23 s, 95.2 s, 1.67 min, 95.0 min, 1.67 h.
    """
    seconds = float(f"{seconds:.3g}")
    if seconds >= 100 * 60:
        return f"{_three_digits(seconds / 3600)}\u202fh"
    elif seconds >= 100:
        return f"{_three_digits(seconds / 60)}\u202fmin"
    elif seconds >= 1:
        return f"{_three_digits(seconds)}\u202fs"
    else:
        return f"{_three_digits(seconds * 1000)}\u202fms"


def format_memory(bytes_value: float) -> str:
    """Format memory usage in bytes to a human-readable string."""
    if bytes_value >= 1024 * 1024 * 1024:
        return f"{bytes_value / (1024 * 1024 * 1024):.1f}\u202fGB"
    elif bytes_value >= 1024 * 1024:
        return f"{bytes_value / (1024 * 1024):.1f}\u202fMB"
    elif bytes_value >= 1024:
        return f"{bytes_value / 1024:.1f}\u202fKB"
    else:
        return f"{bytes_value:.0f}\u202fB"


def format_unitless(count: int) -> str:
    """Format unitless count to a human-readable string with SI prefixes."""
    if count >= 1_000_000_000_000:
        return f"{count / 1_000_000_000_000:.1f}\u202fT"
    elif count >= 1_000_000_000:
        return f"{count / 1_000_000_000:.1f}\u202fG"
    elif count >= 1_000_000:
        return f"{count / 1_000_000:.1f}\u202fM"
    elif count >= 1_000:
        return f"{count / 1_000:.1f}\u202fk"
    else:
        return str(count)


def format_relative_perf(current: float, baseline: float) -> str:
    """Format performance relative to a baseline.

    Changes between -50% and +100% are shown as a percentage; larger changes
    as a factor (e.g. ÷3.5 for improvements, ×2.3 for regressions), which is
    more legible than -99% or +470%.
    """
    ratio = current / baseline
    if ratio < 0.5 or ratio > 2:
        factor = 1 / ratio if ratio < 1 else ratio
        factor_str = f"{factor:.0f}" if factor >= 10 else f"{factor:.1f}"
        return ("÷" if ratio < 1 else "×") + factor_str
    percent = round((ratio - 1) * 100)
    return f"+{percent}%" if percent > 0 else f"{percent}%"


def format_instructions(instruction_count: int) -> str:
    """Format instruction count to a human-readable string with SI prefixes."""
    if instruction_count >= 1_000_000_000_000:
        return f"{instruction_count / 1_000_000_000_000:.1f}\u202fT"
    elif instruction_count >= 1_000_000_000:
        return f"{instruction_count / 1_000_000_000:.1f}\u202fG"
    elif instruction_count >= 1_000_000:
        return f"{instruction_count / 1_000_000:.1f}\u202fM"
    elif instruction_count >= 1_000:
        return f"{instruction_count / 1_000:.1f}\u202fk"
    else:
        return str(instruction_count)


def convert_instructions_to_time(instructions: int, instructions_per_second: float) -> float:
    """Convert instruction count to equivalent time in seconds."""
    if instructions_per_second > 0 and instructions > 0:
        return instructions / instructions_per_second
    return 0.0


def render_markdown(text: str) -> str:
    """Render markdown text to HTML."""
    if not text:
        return ""

    # Configure markdown with extensions for better HTML output
    md = markdown.Markdown(extensions=['extra', 'codehilite', 'toc'])
    return md.convert(text.strip())


def extract_ndjson_metadata(ndjson_file: Path) -> dict:
    """Extract metadata from the first line of an NDJSON file.

    Returns a dict with extracted version information:
    - lean4export_version: Version of lean4export tool (if available)
    - lean_version: Version of Lean compiler (if available)
    - lean_githash: Git hash of Lean compiler (if available)
    """
    metadata = {}
    try:
        with open(ndjson_file, 'r') as f:
            first_line = f.readline().strip()
            if first_line:
                data = json.loads(first_line)
                # Look for metadata structure
                if "meta" in data:
                    meta = data["meta"]
                    # Extract lean4export version
                    if "exporter" in meta and "version" in meta["exporter"]:
                        metadata["lean4export_version"] = meta["exporter"]["version"]
                    # Extract Lean version info
                    if "lean" in meta:
                        lean_info = meta["lean"]
                        if "version" in lean_info:
                            metadata["lean_version"] = lean_info["version"]
                        if "githash" in lean_info:
                            metadata["lean_githash"] = lean_info["githash"]
    except Exception:
        # Silently ignore metadata extraction errors
        pass

    return metadata


# How much of a checker's stdout and stderr is kept: the first and the last
# OUTPUT_LINES lines, each part at most OUTPUT_BYTES bytes. Enough for a
# message or a backtrace, while a checker that prints every declaration it
# checks cannot exhaust the memory of the runner or bloat results.json and
# the site.
OUTPUT_LINES = 100
OUTPUT_BYTES = 8 * 1024


class BoundedOutput:
    """Collects a stream, keeping only its beginning and its end.

    Feed it chunks of bytes; `text()` then returns the stream if it is within
    the limits, and otherwise its first and last lines with a note on what
    was omitted in between. Memory use is bounded no matter how much is fed.
    """

    def __init__(self, lines: int = OUTPUT_LINES, max_bytes: int = OUTPUT_BYTES):
        self.lines = lines
        self.max_bytes = max_bytes
        self.head = bytearray()
        self.tail = bytearray()
        self.omitted_bytes = 0
        self.omitted_lines = 0
        # The last omitted byte, if any
        self.before_tail = None

    def feed(self, chunk: bytes) -> None:
        if len(self.head) < self.max_bytes:
            take = self.max_bytes - len(self.head)
            self.head += chunk[:take]
            chunk = chunk[take:]
        self.tail += chunk
        excess = len(self.tail) - self.max_bytes
        if excess > 0:
            self.omitted_bytes += excess
            self.omitted_lines += self.tail.count(b"\n", 0, excess)
            self.before_tail = self.tail[excess - 1]
            del self.tail[:excess]

    def text(self) -> str:
        head, tail = bytes(self.head), bytes(self.tail)
        if self.omitted_bytes == 0 and (head + tail).count(b"\n") <= 2 * self.lines:
            return (head + tail).decode(errors="replace")

        # Keep the first lines of the head, up to its last complete line
        newlines = [i for i, c in enumerate(head) if c == ord("\n")]
        if len(newlines) > self.lines:
            cut = newlines[self.lines - 1] + 1
        elif newlines:
            cut = newlines[-1] + 1
        else:
            cut = len(head)
        kept_head = head[:cut]

        # If nothing was omitted, the tail may extend into what of the head
        # is not kept
        if self.omitted_bytes == 0:
            rest = head[cut:] + tail
            tail = rest[-self.max_bytes:]
            before = rest[:len(rest) - len(tail)]
            before_tail = before[-1] if before else (kept_head[-1] if kept_head else None)
        else:
            before_tail = self.before_tail
        # Keep the last lines of the tail, from its first complete line
        newlines = [i for i, c in enumerate(tail) if c == ord("\n")]
        if tail.endswith(b"\n"):
            newlines.pop()
        if len(newlines) >= self.lines:
            start = newlines[-self.lines] + 1
        elif newlines and before_tail != ord("\n"):
            start = newlines[0] + 1
        else:
            start = 0
        kept_tail = tail[start:]

        omitted_bytes = (len(head) + len(self.tail) + self.omitted_bytes
                         - len(kept_head) - len(kept_tail))
        omitted_lines = ((head + bytes(self.tail)).count(b"\n") + self.omitted_lines
                         - kept_head.count(b"\n") - kept_tail.count(b"\n"))
        note = f"[… {omitted_lines} lines ({format_memory(omitted_bytes)}) omitted …]\n"
        if kept_head and not kept_head.endswith(b"\n"):
            note = "\n" + note
        return kept_head.decode(errors="replace") + note + kept_tail.decode(errors="replace")


class TreeMemorySampler:
    """Samples the memory of a whole process tree.

    GNU time's %M is the largest RSS of any single process, so for a checker
    that runs as several processes (e.g. one forked worker per CPU) it
    reports the memory of one worker, not of the run. This sampler sums the
    proportional set size (PSS, from /proc/PID/smaps_rollup) over the
    processes below the measured one and keeps the largest sum it sees.
    PSS divides each page among the processes that map it, so pages shared
    after fork() count once in the sum; for a single process PSS is its RSS
    less what it shares with other programs (e.g. libc).

    The root of the tree and its direct children (the `perf` and `time`
    wrappers) are left out. Only Linux has smaps_rollup; elsewhere `peak`
    stays 0.
    """

    # Seconds between samples: INTERVAL, or longer if a sample takes longer
    # than that. Reading smaps_rollup walks the page tables under the
    # process's mmap lock (~0.1 s for 8 workers with 2.6 GB in total), so
    # sampling slows a checker that faults or maps memory meanwhile: on
    # rpylean/mathlib, 0.02 s cost +7% wall time, 0.25 s +3% and found
    # within 2-5% of the cgroup's memory.peak.
    INTERVAL = 0.25
    COST_FACTOR = 1

    def __init__(self):
        self.peak = 0
        self._stop = threading.Event()
        self._thread = None

    @staticmethod
    def available() -> bool:
        return os.path.exists("/proc/self/smaps_rollup")

    @staticmethod
    def _pss(pid: int) -> int:
        try:
            with open(f"/proc/{pid}/smaps_rollup") as f:
                for line in f:
                    if line.startswith("Pss:"):
                        return int(line.split()[1]) * 1024
        except (OSError, ValueError, IndexError):
            pass
        return 0

    @staticmethod
    def _children() -> dict[int, list[int]]:
        children: dict[int, list[int]] = {}
        for entry in os.listdir("/proc"):
            if not entry.isdigit():
                continue
            try:
                with open(f"/proc/{entry}/stat") as f:
                    stat = f.read()
                # The command name may contain spaces and parentheses
                ppid = int(stat[stat.rfind(")") + 2:].split()[1])
            except (OSError, ValueError, IndexError):
                continue
            children.setdefault(ppid, []).append(int(entry))
        return children

    def _sample(self, root: int):
        children = self._children()
        stack = [g for c in children.get(root, []) for g in children.get(c, [])]
        total = 0
        while stack:
            pid = stack.pop()
            total += self._pss(pid)
            stack.extend(children.get(pid, []))
        self.peak = max(self.peak, total)

    def start(self, root: int):
        if not self.available():
            return

        def run():
            while not self._stop.is_set():
                started = time.monotonic()
                self._sample(root)
                cost = time.monotonic() - started
                self._stop.wait(max(self.INTERVAL, self.COST_FACTOR * cost))

        self._thread = threading.Thread(target=run, daemon=True)
        self._thread.start()

    def stop(self):
        self._stop.set()
        if self._thread is not None:
            self._thread.join()


def _run_process(
    cmd: str | list[str],
    cwd: Path | None = None,
    env: dict | None = None,
    shell: bool = False,
    capture_output: bool = True,
    timeout: float | None = None,
    bound_output: bool = False,
    sampler: TreeMemorySampler | None = None,
) -> subprocess.CompletedProcess:
    """Like subprocess.run, but with a timeout that kills the whole process group.

    With a timeout, the command is started in a new session, so that on timeout
    not only the direct child (which may be a `perf`/`time` wrapper or a shell)
    but also everything it spawned is killed. The returned CompletedProcess has
    an additional `timed_out` attribute.

    With `bound_output`, only the beginning and the end of the captured stdout
    and stderr are kept, see `BoundedOutput`.
    """
    bound_output = bound_output and capture_output
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env,
        shell=shell,
        stdout=subprocess.PIPE if capture_output else None,
        stderr=subprocess.PIPE if capture_output else None,
        text=not bound_output,
        # Only detach from our process group when we need to kill the group
        # ourselves; otherwise Ctrl-C would no longer reach the child.
        start_new_session=timeout is not None,
    )
    if sampler is not None:
        sampler.start(proc.pid)

    def kill_group():
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    if bound_output:
        outputs = (BoundedOutput(), BoundedOutput())

        def drain(pipe, bounded):
            with pipe:
                for chunk in iter(lambda: pipe.read1(65536), b""):
                    bounded.feed(chunk)

        readers = [
            threading.Thread(target=drain, args=(pipe, bounded), daemon=True)
            for pipe, bounded in zip((proc.stdout, proc.stderr), outputs)
        ]
        for reader in readers:
            reader.start()

        def communicate(timeout=None):
            proc.wait(timeout=timeout)
            for reader in readers:
                reader.join()
            return tuple(bounded.text() for bounded in outputs)
    else:
        communicate = proc.communicate

    timed_out = False
    try:
        stdout, stderr = communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        kill_group()
        stdout, stderr = communicate()
    except KeyboardInterrupt:
        # In a new session the child does not see the terminal's SIGINT
        if timeout is not None:
            kill_group()
        raise
    finally:
        if sampler is not None:
            sampler.stop()
    result = subprocess.CompletedProcess(proc.args, proc.returncode, stdout, stderr)
    result.timed_out = timed_out
    return result


def measure_perf_with_fallback(
    cmd: str | list[str],
    cwd: Path | None = None,
    env: dict | None = None,
    shell: bool = False,
    capture_output: bool = True,
    timeout: float | None = None,
    bound_output: bool = False,
) -> tuple[subprocess.CompletedProcess, dict]:
    """Run a command and measure performance metrics using perf + GNU time, with fallback.

    Returns:
        Tuple of (subprocess result, metrics dict)

    Metrics dict contains:
    - wall_time: Wall clock time in seconds
    - cpu_time: CPU time in seconds (measured via perf task-clock)
    - max_rss: Peak memory in bytes: the larger of GNU time's maximum RSS
      (the largest single process) and the peak of the summed PSS of all
      processes of the command (see `TreeMemorySampler`), so that a checker
      running as several processes is charged for all of them
    - instructions: Instruction count (measured via perf)

    If `timeout` (in seconds) is given and exceeded, the command is killed and
    the result has `timed_out` set to True.
    """
    # Record wall time manually as fallback
    start_wall_time = time.time()

    # Try to use perf if available
    metrics = {}
    use_perf = False

    # Check if perf is available
    try:
        perf_check = subprocess.run(
            ["perf", "--version"],
            capture_output=True,
            timeout=2
        )
        if perf_check.returncode == 0:
            use_perf = True
    except (FileNotFoundError, subprocess.TimeoutExpired):
        use_perf = False

    if use_perf:
        # Use perf + GNU time for comprehensive measurements
        with tempfile.NamedTemporaryFile(mode='w+', delete=False, suffix=".perf") as perf_tmp:
            perf_tmp_path = perf_tmp.name

        with tempfile.NamedTemporaryFile(mode='w+', delete=False, suffix=".time") as time_tmp:
            time_tmp_path = time_tmp.name

        try:
            # Build nested command: perf stat ... -- time -f "..." -o tmpfile -- original_command
            perf_cmd = [
                "perf", "stat", "-j", "-o", perf_tmp_path,
                "-e", "duration_time",  # wall-clock time
                "-e", "task-clock",     # cpu time
                "-e", "instructions",   # instruction count
                "--"
            ]

            # Add GNU time wrapper for max RSS measurement
            time_fmt = "real_seconds=%e\nuser_seconds=%U\nsys_seconds=%S\nmax_rss_kb=%M"
            time_cmd = ["time", "-f", time_fmt, "-o", time_tmp_path, "--"]

            if isinstance(cmd, list):
                full_cmd = perf_cmd + time_cmd + cmd
            else:
                if shell:
                    full_cmd = perf_cmd + time_cmd + ["sh", "-c", cmd]
                else:
                    full_cmd = perf_cmd + time_cmd + cmd.split()

            # Set up environment
            perf_env = (env or os.environ).copy()
            perf_env["LC_ALL"] = "C"  # Ensure perf outputs valid JSON

            # Run with nested perf + time, sampling the memory of the
            # processes below them
            sampler = TreeMemorySampler()
            result = _run_process(
                full_cmd,
                cwd=cwd,
                env=perf_env,
                shell=False,
                capture_output=capture_output,
                timeout=timeout,
                bound_output=bound_output,
                sampler=sampler,
            )

            # Parse perf output
            perf_metrics = {}
            try:
                with open(perf_tmp_path, 'r') as f:
                    for line in f:
                        line = line.strip()
                        if line:
                            try:
                                data = json.loads(line)
                                if "event" in data and "counter-value" in data:
                                    # Strip modifiers like ":u" that perf appends when it
                                    # falls back to user-space-only counting (perf_event_paranoid=2)
                                    event = data["event"].split(":")[0]
                                    value = float(data["counter-value"])
                                    unit = data.get("unit", "")

                                    if event in ["duration_time", "task-clock"]:
                                        # Time events are in nanoseconds by default
                                        if unit == "msec":
                                            value *= 1e-3
                                        elif unit == "ns" or unit == "":
                                            value *= 1e-9  # Convert nanoseconds to seconds
                                        perf_metrics[event] = value
                                    elif event == "instructions":
                                        # Instructions are count (no unit conversion needed)
                                        perf_metrics[event] = int(value)
                            except (json.JSONDecodeError, ValueError, KeyError):
                                continue
            except Exception:
                pass

            # Parse GNU time output
            time_metrics = {}
            try:
                with open(time_tmp_path, 'r') as f:
                    for line in f:
                        line = line.strip()
                        if not line:
                            continue
                        if '=' in line:
                            k, v = line.split('=', 1)
                            time_metrics[k.strip()] = v.strip()
            except Exception:
                pass

            # Extract metrics with fallbacks
            metrics["wall_time"] = perf_metrics.get("duration_time", time.time() - start_wall_time)
            metrics["cpu_time"] = perf_metrics.get("task-clock", 0.0)
            metrics["instructions"] = perf_metrics.get("instructions", 0)

            # Peak memory: GNU time sees the largest single process, the
            # sampler the sum over all processes
            try:
                max_rss_kb = int(time_metrics.get("max_rss_kb", "0"))
            except Exception:
                max_rss_kb = 0
            metrics["max_rss"] = max(max_rss_kb * 1024, sampler.peak)  # bytes

        except Exception:
            # If perf+time fails completely, fall back to basic measurement
            use_perf = False
        finally:
            for tmp_path in (perf_tmp_path, time_tmp_path):
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass

    if not use_perf:
        # Final fallback: run normally and measure wall time only
        result = _run_process(
            cmd,
            cwd=cwd,
            env=env,
            shell=shell,
            capture_output=capture_output,
            timeout=timeout,
            bound_output=bound_output,
        )
        metrics["wall_time"] = time.time() - start_wall_time
        metrics["cpu_time"] = 0.0  # Not measured here
        metrics["max_rss"] = 0.0
        metrics["instructions"] = 0

    return result, metrics


def run_cmd(
    cmd: str | list[str],
    cwd: Path | None = None,
    env: dict | None = None,
    shell: bool = False,
    capture_output: bool = True,
    measure_perf: bool = False,
    print_on_failure: bool = False,
    timeout: float | None = None,
    bound_output: bool = False,
) -> subprocess.CompletedProcess:
    """Run a command with optional verbose output and performance measurement.

    Args:
        cmd: Command to run (string for shell=True, list for shell=False)
        cwd: Working directory
        env: Environment variables
        shell: Whether to run as shell command
        capture_output: Whether to capture stdout/stderr
        measure_perf: Whether to measure detailed performance metrics
        print_on_failure: Whether to print stdout/stderr when the command fails
        timeout: Kill the command (and its process group) after this many seconds
        bound_output: Keep only the beginning and end of stdout/stderr

    Returns:
        CompletedProcess instance with additional attributes:
        - wall_time: Wall clock time in seconds
        - cpu_time: CPU time in seconds (if available)
        - max_rss: Maximum RSS in bytes (if available)
        - instructions: Instruction count (if available)
        - timed_out: Whether the command was killed due to the timeout
    """
    global VERBOSE

    # Format command for display
    if isinstance(cmd, list):
        cmd_str = " ".join(cmd)
    else:
        cmd_str = cmd

    if VERBOSE:
        cwd_str = f" (in {cwd})" if cwd else ""
        print(f"    $ {cmd_str}{cwd_str}")

    if measure_perf:
        # Use detailed performance measurement
        result, metrics = measure_perf_with_fallback(
            cmd, cwd=cwd, env=env, shell=shell, capture_output=capture_output, timeout=timeout,
            bound_output=bound_output,
        )

        # Add metrics as attributes to the result
        result.wall_time = metrics["wall_time"]
        result.cpu_time = metrics["cpu_time"]
        result.max_rss = metrics["max_rss"]
        result.instructions = metrics.get("instructions", 0)

        if VERBOSE:
            if result.timed_out:
                status = f"TIMEOUT (after {format_duration(timeout)})"
            else:
                status = "ok" if result.returncode == 0 else f"FAILED (exit {result.returncode})"
            metrics_str = f"wall: {format_duration(result.wall_time)}"
            # Show real CPU time from perf (task-clock), not converted from instructions
            if result.cpu_time > 0:
                metrics_str += f", cpu: {format_duration(result.cpu_time)}"
            metrics_str += f", rss: {format_memory(result.max_rss)}"
            # Show instruction count separately
            if result.instructions > 0:
                metrics_str += f", inst: {result.instructions:,}"
            print(f"      -> {status} ({metrics_str})")
    else:
        # Use simple timing
        start_time = time.time()

        result = _run_process(
            cmd,
            cwd=cwd,
            env=env,
            shell=shell,
            capture_output=capture_output,
            timeout=timeout,
            bound_output=bound_output,
        )

        elapsed = time.time() - start_time

        # Add basic timing as attributes
        result.wall_time = elapsed
        result.cpu_time = 0.0  # Not measured
        result.max_rss = 0.0   # Not measured
        result.instructions = 0  # Not measured

        if VERBOSE:
            if result.timed_out:
                status = f"TIMEOUT (after {format_duration(timeout)})"
            else:
                status = "ok" if result.returncode == 0 else f"FAILED (exit {result.returncode})"
            print(f"      -> {status} in {format_duration(elapsed)}")

    if VERBOSE:
        if result.stdout:
            print(f"      stdout: {result.stdout.replace('\n', '\n               ')}")
        if result.stderr:
            print(f"      stderr: {result.stderr.replace('\n', '\n               ')}")

    if print_on_failure and result.returncode != 0:
        if result.stdout:
            print(f"  stdout: {result.stdout.replace('\n', '\n          ')}")
        if result.stderr:
            print(f"  stderr: {result.stderr.replace('\n', '\n          ')}")

    return result


def get_lean_toolchain(directory: Path) -> str | None:
    """Read the lean-toolchain file from a directory and return the toolchain string.

    Args:
        directory: Directory to look for lean-toolchain file

    Returns:
        Toolchain string (e.g., 'leanprover/lean4:v4.27.0-rc1'), or None if not found
    """
    toolchain_file = directory / "lean-toolchain"
    if toolchain_file.exists():
        try:
            with open(toolchain_file, "r") as f:
                return f.read().strip()
        except Exception as e:
            print(f"  Warning: Could not read {toolchain_file}: {e}")
    return None


def find_bundled_leanexport(cwd: Path) -> Path | None:
    """The `leanexport` binary shipped with the toolchain selected in `cwd`,
    or None if that toolchain does not ship one (Lean before v4.35.0)."""
    result = run_cmd(["elan", "which", "leanexport"], cwd=cwd)
    if result.returncode != 0:
        return None
    return Path(result.stdout.strip())


def run_lean4export(lean4export_bin: Path, module_name: str, export_decls: list | None, cwd: Path, out_file: Path) -> bool:
    """Run lean4export (via lake env) to export a module.

    lean4export_bin: path to the exporter binary (bundled `leanexport` or a
        `lean4export` built by `setup_lean4export`)
    module_name: module name to export
    export_decls: optional list of declaration names to pass after --
    cwd: working directory to run lake env from
    out_file: output path for NDJSON
    """
    if not lean4export_bin.exists():
        print(f"  Error: lean4export binary not found at {lean4export_bin}")
        return False

    # Build command
    cmd = f"lake env {shlex.quote(str(lean4export_bin))} {module_name}"
    if export_decls:
        # Quote each decl for shell safety
        decls = " ".join(shlex.quote(str(d)) for d in export_decls)
        cmd += f" -- {decls}"
    cmd += f" > {shlex.quote(str(out_file))}"

    result = run_cmd(cmd, cwd=cwd, shell=True, print_on_failure=True)
    if result.returncode != 0:
        print(f"  Export failed")
        return False
    return True


def setup_lean4export(toolchain: str) -> Path | None:
    """Clone and build lean4export for a specific Lean toolchain.

    Only needed for toolchains that do not ship `leanexport` themselves (see
    `find_bundled_leanexport`), i.e. before Lean v4.35.0.

    Args:
        toolchain: Lean toolchain string (e.g., 'leanprover/lean4:v4.27.0-rc1')

    Returns:
        Path to lean4export directory for this toolchain, or None on failure

    Note: Failed temporary directories are left in place for debugging purposes.
    """
    # Sanitize toolchain string for use in file paths
    toolchain_dir_name = toolchain.replace("/", "_").replace(":", "_")
    build_base_dir = get_project_root() / "_build"
    lean4export_dir = build_base_dir / "lean4export" / toolchain_dir_name

    if not lean4export_dir.exists():
        print(f"  Cloning lean4export for toolchain {toolchain}...")

        # Work in temporary directory first
        lean4export_tmp_dir = Path(str(lean4export_dir) + ".tmp")

        # Clean up any existing temporary directory
        if lean4export_tmp_dir.exists():
            shutil.rmtree(lean4export_tmp_dir)

        lean4export_tmp_dir.mkdir(parents=True, exist_ok=True)

        clone_cmd = ["git", "clone", "--branch", "master",
                    "https://github.com/leanprover/lean4export",
                    str(lean4export_tmp_dir)]
        result = run_cmd(clone_cmd)
        if result.returncode != 0:
            print(f"  Error cloning lean4export: {result.stderr}")
            return None

        # Set the specific toolchain
        toolchain_file = lean4export_tmp_dir / "lean-toolchain"
        try:
            with open(toolchain_file, "w") as f:
                f.write(toolchain + "\n")
        except Exception as e:
            print(f"  Error writing lean-toolchain file: {e}")
            return None

        print(f"  Building lean4export with toolchain {toolchain}...")
        result = run_cmd("lake build", cwd=lean4export_tmp_dir, shell=True, print_on_failure=True)
        if result.returncode != 0:
            print(f"  Error building lean4export")
            return None

        # Move temporary directory to final location atomically
        try:
            lean4export_tmp_dir.rename(lean4export_dir)
        except Exception as e:
            print(f"  Error moving lean4export directory to final location: {e}")
            return None

    return lean4export_dir


def load_yaml_files(directory: Path, schema_name: str) -> list[dict]:
    """Load all YAML files from a directory with schema validation."""
    items = []
    if not directory.exists():
        return items

    # Sort files alphabetically to avoid dependency on filesystem order
    # Search recursively so tests can be organized in subdirectories
    for file in sorted(directory.rglob("*.yaml")):
        with open(file, "r") as f:
            data = yaml.safe_load(f)

            # Validate against schema before processing
            validate_yaml_data(data, schema_name, file)

            data["_file"] = file.name
            # Derive name from relative path (without .yaml extension)
            # e.g. tests/perf/app-lam.yaml -> "perf/app-lam"
            data["name"] = str(file.relative_to(directory).with_suffix(""))

            items.append(data)
    return items


def checker_commit_date(checker: dict, build_dir: Path) -> str | None:
    """The commit date (not the author date) of the pinned revision of a
    checker fetched from git, in UTC and ISO 8601 format, read from its
    checkout in build_dir. It is recorded with the results of the checker
    (see `cmd_run_checker`), so that the site can show it without fetching
    the checker itself."""
    rev = checker.get("rev")
    src_dir = build_dir / checker["name"] / "src"
    if not (checker.get("url") and rev and (src_dir / ".git").exists()):
        return None
    result = subprocess.run(
        ["git", "show", "--no-patch", "--date=iso-strict-local", "--format=%cd", f"{rev}^{{commit}}"],
        cwd=src_dir, capture_output=True, text=True, env={**os.environ, "TZ": "UTC"},
    )
    if result.returncode != 0:
        print(f"  Could not determine the commit date of {checker['name']}: {result.stderr.strip()}")
        return None
    return result.stdout.strip() or None


def load_test_descriptions() -> list[dict]:
    """Load test YAML definitions for accessing descriptions and configuration."""
    return load_yaml_files(get_project_root() / "tests", "test")


def load_checkers() -> list[dict]:
    """Load all checker definitions, filtering out disabled ones."""
    all_checkers = load_yaml_files(get_project_root() / "checkers", "checker")
    for checker in all_checkers:
        # Normalize `declines` (a single test name or a list) to a list
        declines = checker.get("declines", [])
        checker["declines"] = [declines] if isinstance(declines, str) else declines
    # Filter out disabled checkers
    return [checker for checker in all_checkers if not checker.get("disable", False)]


def find_test_by_name(name: str) -> dict | None:
    """Find a test by name (including expanded subtests)."""
    results = find_items_by_pattern(name, "tests")
    return results[0] if results else None


def find_checker_by_name(name: str) -> dict | None:
    """Find a checker by name."""
    results = find_items_by_pattern(name, "checkers")
    return results[0] if results else None


def find_items_by_pattern(pattern: str, item_type: str) -> list[dict]:
    """Find tests or checkers by glob pattern.

    Args:
        pattern: Name or glob pattern to match against
        item_type: "tests" or "checkers"

    Returns:
        List of matching items (tests or checkers)
    """
    if item_type == "tests":
        items = load_tests()
    elif item_type == "checkers":
        items = load_checkers()
    else:
        raise ValueError(f"Invalid item_type: {item_type}")

    # If pattern contains glob characters, use glob matching
    if any(char in pattern for char in ['*', '?', '[', ']']):
        return [item for item in items if fnmatch.fnmatch(item["name"], pattern)]
    else:
        # Exact match
        return [item for item in items if item["name"] == pattern]


# =============================================================================
# Source hashes - deciding whether a result is still valid
# =============================================================================


def source_hash(config: dict, item_type: str) -> str:
    """A hash of everything in this repository that a checker or test is made
    from, so that a result of a checker on a test remains valid as long as the
    hashes of both are unchanged.

    It covers the YAML file and the local files it refers to (`dir`,
    `leanfile`, `file`, and for `leanfile` tests the toolchain in tests/), and
    for checkers also flake.lock, which pins the compilers they are built
    with. Remote sources are covered by the pinned revision in the YAML file.
    What it cannot see, such as changes to this script, is covered by
    `RESULTS_VERSION` (and for tests also `TEST_CACHE_VERSION`).

    Args:
        config: Checker or test configuration, as loaded from its YAML file
        item_type: "tests" or "checkers"
    """
    root = get_project_root()
    paths = [Path(item_type) / f"{config['name']}.yaml"]
    if config.get("dir"):
        # The local directory of a checker is relative to checkers/ (see
        # `build_checker`), that of a test to the project root
        paths.append(Path("checkers") / config["dir"] if item_type == "checkers" else Path(config["dir"]))
    for key in ("leanfile", "file"):
        if config.get(key):
            paths.append(Path(config[key]))
    if config.get("leanfile"):
        paths.append(Path("tests") / "lean-toolchain")
    if item_type == "checkers":
        paths.append(Path("flake.lock"))

    # Only the tracked files, so that build products in a local directory
    # (such as the .lake directory of the tutorial) do not affect the hash
    result = subprocess.run(
        ["git", "ls-files", "-z", "--", *map(str, paths)],
        cwd=root, capture_output=True, check=True,
    )
    files = sorted(set(result.stdout.decode().split("\0")) - {""})

    sha256 = hashlib.sha256()
    versions = f"{item_type} results v{RESULTS_VERSION}"
    if item_type == "tests":
        versions += f" export v{TEST_CACHE_VERSION}"
    for name, data in [("versions", versions.encode())] + [
        (file, (root / file).read_bytes()) for file in files if (root / file).is_file()
    ]:
        # Length-prefixed, so that no two lists of files hash alike
        for part in (name.encode(), data):
            sha256.update(len(part).to_bytes(8, "big"))
            sha256.update(part)
    return sha256.hexdigest()[:16]


def test_source_hashes() -> dict[str, str]:
    """The source hashes of all tests, by name (of the YAML file)."""
    return {test["name"]: source_hash(test, "tests") for test in load_test_descriptions()}


def base_test_name(test_name: str, test_names) -> str | None:
    """The name of the YAML file a test comes from, among `test_names`.

    This is the test itself, except for the subtests of a `multiple` test,
    which are named <test>/<subtest>.
    """
    if test_name in test_names:
        return test_name
    parent = test_name.rsplit("/", 1)[0]
    if parent in test_names:
        return parent
    return None


def run_provenance() -> dict:
    """The date of a result, and the CI run and job it was produced in (if
    any). The job is only known if the workflow passes its id as
    GITHUB_JOB_ID, as GitHub does not set it in the environment."""
    provenance = {
        "date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC"),
    }
    github_server = os.environ.get("GITHUB_SERVER_URL")
    github_repo = os.environ.get("GITHUB_REPOSITORY")
    github_run_id = os.environ.get("GITHUB_RUN_ID")
    if github_server and github_repo and github_run_id:
        provenance["github_run_id"] = github_run_id
        provenance["github_run_url"] = f"{github_server}/{github_repo}/actions/runs/{github_run_id}"
        github_job_id = os.environ.get("GITHUB_JOB_ID")
        if github_job_id:
            provenance["github_job_url"] = f"{provenance['github_run_url']}/job/{github_job_id}"
    return provenance


# =============================================================================
# Source setup - shared by tests and checkers
# =============================================================================


def setup_source_directory(
    config: dict,
    base_dir: Path,
    local_base_path: Path | None = None,
) -> Path | None:
    """Set up a source directory for tests or checkers.

    Handles four cases:
    - url: Clone a git repository
    - dir: Use a local directory
    - leanfile: Set up a standalone Test module from a Lean file
    - neither: Create an empty directory

    Args:
        config: Test or checker configuration dict with name, url, dir, ref, rev, leanfile
        base_dir: Base directory where the work/build directory should be created
        local_base_path: Base path for local directories (defaults to project root)

    Returns the working directory path, or None on failure.
    """
    name = config["name"]
    url = config.get("url")
    local_dir = config.get("dir")
    lean_file_path = config.get("leanfile")
    ref = config.get("ref")
    rev = config.get("rev")

    if local_base_path is None:
        local_base_path = get_project_root()

    work_dir = base_dir / name

    # Clean up existing work directory
    if work_dir.exists():
        shutil.rmtree(work_dir)
    work_dir.mkdir(parents=True, exist_ok=True)

    src_dir = work_dir / "src"

    if url and rev:
        # Fetch just the pinned revision, without the history of the repository
        # (GitHub serves any commit by its hash). This still gives a git checkout
        # with an `origin` remote, which some builds rely on: Mathlib's
        # `lake exe cache get` asks git for the remote and the current commit.
        print(f"  Fetching {url} at {rev}...")
        src_dir.mkdir()
        for cmd in (["git", "init", "--quiet"],
                    ["git", "remote", "add", "origin", url],
                    ["git", "fetch", "--depth", "1", "origin", rev],
                    ["git", "checkout", "--quiet", "FETCH_HEAD"]):
            result = run_cmd(cmd, cwd=src_dir)
            if result.returncode != 0:
                print(f"  Error running {' '.join(cmd)}: {result.stderr}")
                return None

        return src_dir

    elif url:
        # Clone from git repository
        print(f"  Cloning {url}...")
        clone_cmd = ["git", "clone"]
        if ref:
            clone_cmd.extend(["--branch", ref])
        clone_cmd.extend([url, str(src_dir)])

        result = run_cmd(clone_cmd)
        if result.returncode != 0:
            print(f"  Error cloning: {result.stderr}")
            return None

        return src_dir

    elif local_dir:
        # Use a local directory (copy it to work dir)
        source_dir = local_base_path / local_dir
        if not source_dir.exists():
            print(f"  Source directory not found: {source_dir}")
            return None

        shutil.copytree(source_dir, src_dir)
        print(f"  Copied {source_dir} to {src_dir}")
        return src_dir

    elif lean_file_path:
        # Set up a standalone Test module from a Lean file
        source_file = get_project_root() / lean_file_path
        if not source_file.exists():
            print(f"  Source file not found: {source_file}")
            return None

        # Create src directory and copy the lean file as Test.lean
        src_dir.mkdir(parents=True, exist_ok=True)
        dest_file = src_dir / "Test.lean"
        shutil.copy(source_file, dest_file)
        print(f"  Copied {source_file} to {dest_file}")

        # Copy lean-toolchain from tests/ directory to src directory (for consistency with url flow)
        tests_toolchain = get_project_root() / "tests" / "lean-toolchain"
        dest_toolchain = src_dir / "lean-toolchain"
        if tests_toolchain.exists():
            shutil.copy(tests_toolchain, dest_toolchain)
            print("  Copied lean-toolchain from tests/ to src directory")
        else:
            print("  Warning: No lean-toolchain file found in tests/ directory")

        # Create a trivial lakefile in the src directory
        lakefile_content = '''name = "test"

[[lean_lib]]
name = "Test"'''
        lakefile_path = src_dir / "lakefile.toml"
        with open(lakefile_path, "w") as f:
            f.write(lakefile_content)
        print("  Created trivial lakefile")

        return src_dir

    else:
        # Empty directory
        src_dir.mkdir(parents=True, exist_ok=True)
        return src_dir


# =============================================================================
# build-test command
# =============================================================================


def _gather_ndjson_stats(ndjson_file: Path) -> dict:
    """Gather size, line count, hash, and metadata from an NDJSON file."""
    file_size = ndjson_file.stat().st_size
    # Line count and hash in one pass; exports can be large. The hash is
    # only recorded in results.json, to pin down which export was checked.
    line_count = 0
    sha256 = hashlib.sha256()
    last = b"\n"
    with open(ndjson_file, "rb") as f:
        while chunk := f.read(1 << 20):
            line_count += chunk.count(b"\n")
            sha256.update(chunk)
            last = chunk[-1:]
    if last != b"\n":
        # A final line without a trailing newline counts as well
        line_count += 1
    metadata = extract_ndjson_metadata(ndjson_file)
    return {
        "size": file_size,
        "size_str": format_memory(file_size),
        "lines": line_count,
        "lines_str": format_unitless(line_count),
        "sha256": sha256.hexdigest(),
        **metadata,
    }


def test_cache_key(test: dict) -> str | None:
    """The key under which the export of a test is cached, or None if the
    test cannot be cached.

    Only tests whose export is fully determined by their description can be
    cached: those fetched from a repository at a pinned revision, without any
    local sources. Their key is computed from the description alone (the
    whole YAML file), so a cache hit needs neither the sources nor the
    toolchain. What the key cannot see, such as the version of lean4export
    used, is covered by `TEST_CACHE_VERSION`. The revision is part of the key
    only to make cache entries easier to tell apart.
    """
    if not (test.get("url") and test.get("rev")) or test.get("multiple"):
        return None
    yaml_file = get_project_root() / "tests" / f"{test['name']}.yaml"
    digest = hashlib.sha256(yaml_file.read_bytes()).hexdigest()
    return f"{test['rev'][:12]}-v{TEST_CACHE_VERSION}-{digest[:16]}"


def get_default_test_cache_dir() -> Path:
    """The default location of the test export cache (see `build-test --cache`)."""
    cache_home = os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    return Path(cache_home) / "lean-kernel-arena" / "tests"


def restore_cached_test(name: str, key: str, cache_dir: Path, output_file: Path) -> dict | None:
    """Link the cached export of a test to `output_file`, returning its cached
    statistics, or None if it is not cached."""
    cached = cache_dir / name / f"{key}.ndjson"
    cached_stats = cache_dir / name / f"{key}.stats.json"
    if not (cached.exists() and cached_stats.exists()):
        return None
    try:
        with open(cached_stats) as f:
            stats = json.load(f)
    except (OSError, json.JSONDecodeError) as e:
        print(f"  Warning: ignoring unreadable cache entry {cached_stats}: {e}")
        return None
    # A symbolic link, as the cache may well be on another file system, and
    # copying the larger exports would take a while
    output_file.unlink(missing_ok=True)
    output_file.symlink_to(cached)
    print(f"  Using cached export {cached}")
    return stats


def store_cached_test(name: str, key: str, cache_dir: Path, output_file: Path, stats: dict) -> None:
    """Put the export of a test and its statistics into the cache, replacing
    any other cached export of the same test."""
    entry_dir = cache_dir / name
    entry_dir.mkdir(parents=True, exist_ok=True)
    # Write under temporary names first, so that an interrupted write leaves
    # no entry behind that looks complete
    tmp = entry_dir / f"{key}.ndjson.tmp"
    shutil.copyfile(output_file, tmp)
    with open(entry_dir / f"{key}.stats.json.tmp", "w") as f:
        json.dump(stats, f, indent=2)
    for old in entry_dir.iterdir():
        if old.name.split(".", 1)[0] != key:
            old.unlink()
    tmp.rename(entry_dir / f"{key}.ndjson")
    (entry_dir / f"{key}.stats.json.tmp").rename(entry_dir / f"{key}.stats.json")
    print(f"  Cached export as {entry_dir / key}.ndjson")


def create_test(test: dict, output_dir: Path, cache_dir: Path | None = None) -> bool:
    """Create a single test.

    With `cache_dir`, the export of a test that can be cached (see
    `test_cache_key`) is taken from there if present, and stored there after
    it was built otherwise.
    """
    name = test["name"]
    module = test.get("module")
    run_cmd_str = test.get("run")
    file_path = test.get("file")
    lean_file_path = test.get("leanfile")
    export_decls = test.get("export-decls")
    pre_build = test.get("pre-build")
    multiple = test.get("multiple", False)

    # Determine test type based on fields present
    if module:
        test_type = "module"
    elif run_cmd_str:
        test_type = "run"
    elif lean_file_path:
        test_type = "leanfile"
    elif file_path:
        test_type = "file"
    else:
        print(f"  Error: Test {name} must have 'module', 'run', 'leanfile', or 'file' field")
        return False

    # Validate multiple flag
    if multiple and test_type != "run":
        print(f"  Error: Test {name} uses 'multiple' flag but this is only valid with 'run' field")
        return False

    print(f"Creating test: {name} (type: {test_type}{', multiple' if multiple else ''})")
    output_dir.mkdir(parents=True, exist_ok=True)

    output_file: Path | None = None
    if multiple:
        # For multiple tests, output directory is testname/ instead of testname.ndjson
        final_output_dir = output_dir / name
        tmp_output_dir = output_dir / f"{name}.tmp"
    else:
        # Regular single test
        output_file = output_dir / f"{name}.ndjson"
        tmp_file = output_dir / f"{name}.ndjson.tmp"
        # Ensure parent directories exist (for tests in subdirectories like perf/)
        output_file.parent.mkdir(parents=True, exist_ok=True)

    cache_key = test_cache_key(test)
    cached_stats = None
    if not multiple and cache_dir is not None and cache_key is not None and output_file is not None:
        cached_stats = restore_cached_test(name, cache_key, cache_dir, output_file)

    # Produce .ndjson file(s) based on test type
    if cached_stats is not None:
        pass  # restored from the cache above
    elif file_path:
        # Static file case (no work directory needed)
        if multiple:
            print(f"  Error: Test {name} cannot use 'multiple' flag with static file")
            return False
        source_file = get_project_root() / file_path
        if not source_file.exists():
            print(f"  Source file not found: {source_file}")
            return False
        shutil.copy(source_file, tmp_file)
        print(f"  Copied {source_file}")

    elif module or lean_file_path:
        # Both module and leanfile variants use lean4export workflow
        # leanfile is treated like module with hardcoded module name "Test"
        work_dir = setup_source_directory(test, output_dir / "work")
        if work_dir is None:
            return False

        # Run pre-build command if specified
        if pre_build:
            print(f"  Running pre-build: {pre_build}")
            result = run_cmd(pre_build, cwd=work_dir, shell=True, print_on_failure=True)
            if result.returncode != 0:
                print(f"  Pre-build failed")
                return False

        build_dir = work_dir

        # Determine module name
        if lean_file_path:
            module_name = "Test"
        else:
            module_name = module

        # Build the module
        print(f"  Building module {module_name}...")
        result = run_cmd(f"lake build {module_name}", cwd=build_dir, shell=True, print_on_failure=True)
        if result.returncode != 0:
            print(f"  Build failed")
            return False

        # Export using lean4export
        if export_decls and not isinstance(export_decls, list):
            print("  Error: export-decls must be a list of strings")
            return False

        if export_decls:
            decls_str = ", ".join(export_decls)
            print(f"  Exporting module {module_name} ({decls_str})...")
        else:
            print(f"  Exporting module {module_name} ...")

        # Use the exporter shipped with the toolchain if there is one, else
        # build lean4export for this toolchain.
        lean4export_bin = find_bundled_leanexport(build_dir)
        if lean4export_bin is None:
            toolchain = get_lean_toolchain(build_dir)
            if not toolchain:
                print(f"  Error: No lean-toolchain found in {build_dir}")
                return False
            lean4export_dir = setup_lean4export(toolchain)
            if lean4export_dir is None:
                return False
            lean4export_bin = lean4export_dir / ".lake" / "build" / "bin" / "lean4export"

        if not run_lean4export(lean4export_bin, module_name, export_decls, cwd=build_dir, out_file=tmp_file):
            return False

    elif run_cmd_str:
        # Set up work directory (url, dir, or empty)
        work_dir = setup_source_directory(test, output_dir / "work")
        if work_dir is None:
            return False

        # Run pre-build command if specified
        if pre_build:
            print(f"  Running pre-build: {pre_build}")
            result = run_cmd(pre_build, cwd=work_dir, shell=True, print_on_failure=True)
            if result.returncode != 0:
                print(f"  Pre-build failed")
                return False

        # Run the script with $OUT environment variable
        print(f"  Running: {run_cmd_str}")
        env = os.environ.copy()

        if multiple:
            # For multiple tests, $OUT points to a temporary directory; remove
            # any leftover outputs of an interrupted earlier run
            if tmp_output_dir.exists():
                shutil.rmtree(tmp_output_dir)
            tmp_output_dir.mkdir(parents=True, exist_ok=True)
            env["OUT"] = str(tmp_output_dir)
        else:
            # For single tests, $OUT points to the output file
            env["OUT"] = str(tmp_file)

        result = run_cmd(run_cmd_str, cwd=work_dir, shell=True, env=env, print_on_failure=True)
        if result.returncode != 0:
            print(f"  Script failed")
            return False

    if multiple:
        # For multiple tests, validate directory structure
        if not tmp_output_dir.exists():
            print(f"  Error: Script did not create output directory {tmp_output_dir}")
            return False

        # Check that we have good/ and/or bad/ subdirectories with .ndjson files
        good_dir = tmp_output_dir / "good"
        bad_dir = tmp_output_dir / "bad"

        subtests_found = []
        if good_dir.exists():
            # Sort files alphabetically to avoid dependency on filesystem order
            for ndjson_file in sorted(good_dir.glob("*.ndjson")):
                subtest_name = ndjson_file.stem
                subtests_found.append((subtest_name, "good"))

        if bad_dir.exists():
            # Sort files alphabetically to avoid dependency on filesystem order
            for ndjson_file in sorted(bad_dir.glob("*.ndjson")):
                subtest_name = ndjson_file.stem
                subtests_found.append((subtest_name, "bad"))

        if not subtests_found:
            print(f"  Error: No .ndjson files found in {tmp_output_dir}/good/ or {tmp_output_dir}/bad/")
            return False

        # Generate stats for each subtest
        build_info = get_build_metadata()
        for subtest_name, outcome in subtests_found:
            subtest_file = tmp_output_dir / outcome / f"{subtest_name}.ndjson"

            stats = _gather_ndjson_stats(subtest_file)
            stats["name"] = f"{name}/{subtest_name}"
            stats["outcome"] = "accept" if outcome == "good" else "reject"
            stats["yaml_file"] = f"tests/{name}.yaml"
            if test.get("timeout"):
                stats["timeout"] = test["timeout"]

            # Generate and store source links from parent test
            stats.update(generate_source_links(test, "tests", build_info.get("git_revision")))

            # Check for subtest-name.info.json file with description
            info_file = tmp_output_dir / outcome / f"{subtest_name}.info.json"
            if info_file.exists():
                try:
                    with open(info_file, "r") as f:
                        info_data = json.load(f)
                    if "description" in info_data:
                        stats["description"] = info_data["description"]
                except Exception as e:
                    print(f"  Warning: Could not read {info_file}: {e}")

            stats_file = tmp_output_dir / outcome / f"{subtest_name}.stats.json"
            with open(stats_file, "w") as f:
                json.dump(stats, f, indent=2)

        # Move to final location after writing statistics
        if final_output_dir.exists():
            shutil.rmtree(final_output_dir)
        tmp_output_dir.rename(final_output_dir)

        print(f"  Created {len(subtests_found)} subtests in {final_output_dir}")
        return True

    else:
        # Single test: move tmp file to final location and gather stats
        if cached_stats is not None:
            stats = cached_stats
        else:
            output_file.unlink(missing_ok=True)
            tmp_file.rename(output_file)
            stats = _gather_ndjson_stats(output_file)
            if cache_dir is not None and cache_key is not None:
                store_cached_test(name, cache_key, cache_dir, output_file, stats)
        # Everything below comes from the test description, not the export, so
        # it is added afresh even to cached statistics
        stats = dict(stats)
        if cache_key is not None:
            stats["cache_key"] = cache_key
        stats["name"] = name
        stats["yaml_file"] = f"tests/{name}.yaml"
        stats["outcome"] = test.get("outcome")

        print(f"  Created {output_file} ({stats['size_str']}, {stats['lines_str']} lines)")

        # Add description from YAML if present
        if test.get("description"):
            stats["description"] = test["description"]

        # Add compare-perf field if present
        if test.get("compare-perf"):
            stats["compare-perf"] = test["compare-perf"]

        # Add skip-on-ci field if present
        if test.get("skip-on-ci"):
            stats["skip-on-ci"] = test["skip-on-ci"]

        # Add timeout field if present
        if test.get("timeout"):
            stats["timeout"] = test["timeout"]

        # Generate and store source links
        build_info = get_build_metadata()
        stats.update(generate_source_links(test, "tests", build_info.get("git_revision")))

        stats_file = output_dir / f"{name}.stats.json"
        with open(stats_file, "w") as f:
            json.dump(stats, f, indent=2)

        return True


def cmd_build_test(args: argparse.Namespace) -> int:
    """Handle the build-test command."""
    output_dir = get_project_root() / "_build" / "tests"

    if args.name:
        # For building, we need to find from base tests, not expanded tests
        base_tests = load_test_descriptions()
        # Use pattern matching on test descriptions
        tests = [test for test in base_tests if any(fnmatch.fnmatch(test["name"], name) for name in args.name)]

        if not tests:
            print(f"No tests found matching pattern(s): {', '.join(args.name)}")
            return 1
    else:
        tests = load_test_descriptions()

    # Filter out tests marked with skip-on-ci
    if args.skip_ci:
        original_count = len(tests)
        tests = [test for test in tests if not test.get("skip-on-ci", False)]
        skipped_count = original_count - len(tests)
        if skipped_count > 0:
            print(f"Skipping {skipped_count} test(s) due to --skip-ci flag")

    # Filter out tests that the given checker declaratively declines
    if args.skip_declined_by:
        checker = find_checker_by_name(args.skip_declined_by)
        if checker is None:
            print(f"No checker found: {args.skip_declined_by}")
            return 1
        declines = set(checker.get("declines", []))
        skipped = [test["name"] for test in tests if test["name"] in declines]
        if skipped:
            tests = [test for test in tests if test["name"] not in declines]
            print(f"Skipping {len(skipped)} test(s) declined by {checker['name']}: {', '.join(skipped)}")

    if not tests:
        print("No tests found.")
        return 0

    cache_dir = None
    if args.cache is not None:
        cache_dir = Path(args.cache) if args.cache else get_default_test_cache_dir()
        print(f"Using the test export cache in {cache_dir}")

    success = 0
    failed = 0
    for test in tests:
        if create_test(test, output_dir, cache_dir):
            success += 1
        else:
            failed += 1

    print(f"\nResults: {success} succeeded, {failed} failed")
    return 0 if failed == 0 else 1


# =============================================================================
# build-checker command
# =============================================================================


def build_checker(checker: dict, build_dir: Path) -> bool:
    """Build a single checker."""
    name = checker["name"]
    version = checker.get("version") or checker.get("rev") or "unknown"
    build_cmd = checker.get("build")

    print(f"Building checker: {name} (version: {version})")

    # Set up source directory (for checkers, local dirs are relative to checkers/ subfolder)
    local_base_path = get_project_root() / "checkers" if checker.get("dir") else get_project_root()
    work_dir = setup_source_directory(checker, build_dir, local_base_path)
    if work_dir is None:
        return False

    # Determine the actual working directory for build commands
    if checker.get("url") or checker.get("dir"):
        # Git repos and local dirs are copied to src/ subdirectory
        actual_work_dir = work_dir
    else:
        # Empty directory case - use the checker directory directly
        actual_work_dir = build_dir / name

    # Run build command if specified
    if build_cmd:
        # Format the build command for display
        if '\n' in build_cmd:
            # Multi-line command: indent each line
            lines = build_cmd.strip().split('\n')
            formatted_cmd = '\n    '.join(lines)
            print(f"  Building:\n    {formatted_cmd}")
        else:
            # Single-line command
            print(f"  Building: {build_cmd}")

        result = run_cmd(build_cmd, cwd=actual_work_dir, shell=True, print_on_failure=True)
        if result.returncode != 0:
            print(f"  Build failed")
            return False

    print(f"  Checker {name} built successfully")
    return True


def cmd_build_checker(args: argparse.Namespace) -> int:
    """Handle the build-checker command."""
    build_dir = get_project_root() / "_build" / "checkers"

    if args.name:
        checkers = find_items_by_pattern(args.name, "checkers")
        if not checkers:
            print(f"No checkers found matching pattern: {args.name}")
            return 1
    else:
        checkers = load_checkers()

    if not checkers:
        print("No checkers found.")
        return 0

    success = 0
    failed = 0
    for checker in checkers:
        if build_checker(checker, build_dir):
            success += 1
        else:
            failed += 1

    print(f"\nResults: {success} succeeded, {failed} failed")
    return 0 if failed == 0 else 1


# =============================================================================
# run command
# =============================================================================


def write_result(result_data: dict, results_dir: Path, provenance: dict | None) -> None:
    """Write a result to its JSON file, together with its provenance (the
    source hashes, date and CI run, see `cmd_run_checker`)."""
    result_data.update(provenance or {})
    results_dir.mkdir(parents=True, exist_ok=True)
    # Replace "/" with "_" for a valid file name
    safe_test_name = result_data["test"].replace("/", "_")
    result_file = results_dir / f"{result_data['checker']}_{safe_test_name}.json"
    with open(result_file, "w") as f:
        json.dump(result_data, f, indent=2)


def write_declined_result(checker_name: str, test_name: str, results_dir: Path, provenance: dict | None = None) -> dict:
    """Record a declaratively declined (checker, test) pair without running the checker."""
    result_data = {
        "checker": checker_name,
        "test": test_name,
        "status": "declined",
        "correctness": "declined",
        "exit_code": 2,
        "wall_time": 0,
        "cpu_time": 0,
        "max_rss": 0,
        "instructions": 0,
        "stdout": "",
        "stderr": "Declined via the `declines` field in the checker configuration; the checker was not run.",
    }
    write_result(result_data, results_dir, provenance)
    return result_data


def run_checker_on_test(checker: dict, test: dict, build_dir: Path, tests_dir: Path, results_dir: Path, provenance: dict | None = None) -> dict:
    """Run a checker on a test and return the result."""
    checker_name = checker["name"]
    test_name = test["name"]
    checker_run_cmd = checker["run"]

    # Tests listed in the checker's `declines` are declined without running
    if test_name in checker.get("declines", []):
        return write_declined_result(checker_name, test_name, results_dir, provenance)

    # Use the file path stored in the test dict
    test_file = test.get("file")

    if test_file is None or not test_file.exists():
        result_data = {
            "checker": checker_name,
            "test": test_name,
            "status": "error",
            "correctness": "error",
            "message": f"Test file not found: {test_file}",
            "exit_code": -1,
            "wall_time": 0,
            "cpu_time": 0,
            "max_rss": 0,
            "instructions": 0,
            "stdout": "",
            "stderr": "",
        }
        write_result(result_data, results_dir, provenance)
        return result_data

    # Determine working directory
    checker_dir = build_dir / checker_name
    if checker.get("url") or checker.get("dir"):
        work_dir = checker_dir / "src"
    else:
        work_dir = checker_dir

    work_dir.mkdir(parents=True, exist_ok=True)

    # Run the checker and track detailed performance metrics
    # Set up environment with IN variable pointing to test file
    env = os.environ.copy()
    env["IN"] = str(test_file)

    # Kill the checker if it exceeds the test's or its own timeout (if any)
    timeouts = [t for t in (test.get("timeout"), checker.get("timeout")) if t is not None]
    timeout = min(timeouts) if timeouts else None

    result = run_cmd(checker_run_cmd, cwd=work_dir, shell=True, env=env, measure_perf=True, timeout=timeout,
                     bound_output=True)

    exit_code = result.returncode
    if result.timed_out:
        status = "timeout"
    elif exit_code == 0:
        status = "accepted"
    elif exit_code == 1:
        status = "rejected"
    elif exit_code == 2:
        status = "declined"
    else:
        status = "error"

    # Determine correctness based on expected outcome
    expected_outcome = test.get("outcome")
    if status == "declined":
        correctness = "declined"
    elif status == "error" or status == "timeout":
        correctness = "error"
    elif expected_outcome == "either":
        # Not settled whether a checker should accept or reject this: both
        # behaviours are acceptable. Excluded from the scoring columns.
        correctness = "either"
    elif expected_outcome == "accept" and status == "accepted":
        correctness = "correct"
    elif expected_outcome == "reject" and status == "rejected":
        correctness = "correct"
    else:
        correctness = "incorrect"

    result_data = {
        "checker": checker_name,
        "test": test_name,
        "status": status,
        "correctness": correctness,
        "exit_code": exit_code,
        "wall_time": result.wall_time,
        "cpu_time": result.cpu_time,
        "max_rss": result.max_rss,
        "instructions": getattr(result, 'instructions', 0),
        "stdout": result.stdout,
        "stderr": result.stderr,
    }
    if timeout is not None:
        result_data["timeout"] = timeout
    if result.timed_out:
        result_data["stderr"] = (
            f"Killed after exceeding the timeout of {format_duration(timeout)}.\n"
            + (result.stderr or "")
        )

    write_result(result_data, results_dir, provenance)

    return result_data


def cmd_run_checker(args: argparse.Namespace) -> int:
    """Handle the run command."""
    build_dir = get_project_root() / "_build" / "checkers"
    tests_dir = get_project_root() / "_build" / "tests"
    results_dir = get_project_root() / "_results"

    # Determine which checkers to run
    if args.checker:
        checkers = find_items_by_pattern(args.checker, "checkers")
        if not checkers:
            print(f"No checkers found matching pattern: {args.checker}")
            return 1
    else:
        checkers = load_checkers()
        # Filter out checkers that weren't built (no build directory exists)
        built_checkers = []
        skipped_checker_names = []
        for checker in checkers:
            checker_dir = build_dir / checker["name"]
            if checker_dir.exists():
                built_checkers.append(checker)
            else:
                skipped_checker_names.append(checker["name"])
        checkers = built_checkers
        if skipped_checker_names:
            print(f"Skipping {len(skipped_checker_names)} checker(s) that weren't built: {', '.join(skipped_checker_names)}")

    # The source hashes of all tests, recorded with each result
    test_hashes = test_source_hashes()

    def selected(test_name: str) -> bool:
        """Whether a test is among those given by --test; the subtests of a
        `multiple` test are also given by the name of the test itself."""
        names = [test_name, base_test_name(test_name, test_hashes)]
        return any(fnmatch.fnmatch(name, pattern) for name in names if name for pattern in args.test)

    # Determine which tests to run, among all built tests
    tests = load_tests()
    if args.test:
        tests = [test for test in tests if selected(test["name"])]
        if not tests and not any(selected(name) for checker in checkers for name in checker["declines"]):
            print(f"No tests found matching pattern(s): {', '.join(args.test)}")
            return 1

    if not checkers:
        print("No built checkers found.")
        return 0

    if not tests and not args.test:
        print("No built tests found.")
        return 0

    run_info = run_provenance()

    def provenance(checker: dict, test_name: str) -> dict:
        base_name = base_test_name(test_name, test_hashes)
        data = {
            "checker_hash": checker["source_hash"],
            "test_hash": test_hashes[base_name] if base_name else None,
            **run_info,
        }
        # Metadata of the checker itself, which only its checkout knows
        if checker["commit_date"]:
            data["checker_commit_date"] = checker["commit_date"]
        return data

    results = []
    for checker in checkers:
        checker["source_hash"] = source_hash(checker, "checkers")
        checker["commit_date"] = checker_commit_date(checker, build_dir)
        for test in tests:
            print(f"Running {checker['name']} on {test['name']}...", end="\n" if VERBOSE else " ")
            result = run_checker_on_test(checker, test, build_dir, tests_dir, results_dir, provenance(checker, test["name"]))
            results.append(result)
            
            # Choose emoji based on status
            status = result.get('status', 'error')
            if status == 'accepted':
                status_emoji = '👍'
            elif status == 'rejected':
                status_emoji = '👎'
            elif status == 'declined':
                status_emoji = '⊘'
            elif status == 'timeout':
                status_emoji = '⌛'
            else:  # error
                status_emoji = '⚠️'
            
            # Choose emoji based on correctness
            correctness = result.get('correctness', 'error')
            if correctness == 'correct':
                correctness_emoji = '✅'
            elif correctness == 'incorrect':
                correctness_emoji = '❌'
            elif correctness == 'declined':
                correctness_emoji = '⊘'
            elif correctness == 'either':
                correctness_emoji = '🤷'
            else:  # error
                correctness_emoji = '⚠️'
            
            print(f"[{status_emoji} {correctness_emoji} {format_duration(result['wall_time'])}]")

        # Also record declaratively declined tests that are not among the
        # built tests (e.g. because `build-test --skip-declined-by` skipped
        # building them).
        built_test_names = {test["name"] for test in tests}
        for declined_name in checker.get("declines", []):
            if declined_name in built_test_names:
                continue
            if args.test and not selected(declined_name):
                continue
            print(f"Declining {declined_name} for {checker['name']} (declared in checker configuration) [⊘]")
            results.append(write_declined_result(checker["name"], declined_name, results_dir, provenance(checker, declined_name)))

    # Summary
    print("\n" + "=" * 60)
    print("Summary:")
    print("=" * 60)

    correctness_counts = {"correct": 0, "incorrect": 0, "either": 0, "declined": 0, "error": 0}
    for r in results:
        correctness = r.get("correctness", "error")
        correctness_counts[correctness] = correctness_counts.get(correctness, 0) + 1

    # Print in order: correct, incorrect, either, declined, error
    for correctness in ["correct", "incorrect", "either", "declined", "error"]:
        count = correctness_counts.get(correctness, 0)
        if count > 0:
            if correctness == "correct":
                emoji = "✅"
            elif correctness == "incorrect":
                emoji = "❌"
            elif correctness == "either":
                emoji = "🤷"
            elif correctness == "declined":
                emoji = "⊘"
            else:  # error
                emoji = "⚠️"
            print(f"  {correctness}: {count} {emoji}")

    return 0


# =============================================================================
# build-site command
# =============================================================================


def load_results() -> dict:
    """Load all result JSON files from _results directory.

    Returns a dict keyed by (checker_name, test_name) tuples.
    """
    results = {}
    results_dir = get_project_root() / "_results"
    if not results_dir.exists():
        return results

    # Sort files alphabetically to avoid dependency on filesystem order
    for file in sorted(results_dir.glob("*.json")):
        with open(file, "r") as f:
            data = json.load(f)
            key = (data["checker"], data["test"])
            results[key] = data

    return results


def load_tests() -> list[dict]:
    """Load all built tests by recursively finding .stats.json files.

    Returns a list of test dictionaries with all data from the stats files.
    Only returns tests that have been successfully built.
    """
    tests = []
    build_tests_dir = get_project_root() / "_build" / "tests"

    if not build_tests_dir.exists():
        return tests

    # Recursively find all .stats.json files, sorted alphabetically
    for stats_file in sorted(build_tests_dir.rglob("*.stats.json")):
        try:
            with open(stats_file, "r") as f:
                test_data = json.load(f)

            # Determine the corresponding .ndjson file path based on stats file location.
            # The .ndjson file may be absent, e.g. when only the stats files were
            # fetched from a CI artifact; such tests can still be shown on the
            # website, but not be run or included in the tarball.
            ndjson_file = stats_file.parent / (stats_file.name.removesuffix('.stats.json') + '.ndjson')
            test_data["file"] = ndjson_file if ndjson_file.exists() else None
            tests.append(test_data)

        except Exception as e:
            print(f"Warning: Could not read stats file {stats_file}: {e}")

    tests.sort(key=lambda t: t["name"])
    return tests


def sort_tests_by_line_count(tests: list[dict]) -> list[dict]:
    """Sort tests by line count in ascending order.

    Args:
        tests: List of test dictionaries with line count data

    Returns:
        Sorted list of tests (ascending by line count)
    """
    def get_line_count(test):
        return test.get("lines", 0)

    return sorted(tests, key=get_line_count)


def compute_checker_stats(checker: dict, tests: list[dict], results: dict) -> dict:
    """Compute statistics for a checker across all tests.

    Returns a dict with:
    - accept_correct: number of tests with outcome=accept that checker accepted
    - accept_wrong: number of tests with outcome=accept that checker rejected
    - accept_declined: number of tests with outcome=accept that checker declined
    - accept_total: number of tests with outcome=accept that weren't declined
    - reject_correct: number of tests with outcome=reject that checker rejected
    - reject_wrong: number of tests with outcome=reject that checker accepted
    - reject_declined: number of tests with outcome=reject that checker declined
    - either_correct: number of tests with outcome=either that checker processed
    - either_declined: number of tests with outcome=either that checker declined
    - declined_count: number of tests that checker declined
    - mathlib_time: wall time for the mathlib test (or None)
    - mathlib_cpu_time: CPU time for the mathlib test (or None)
    - mathlib_max_rss: Max RSS for the mathlib test (or None)
    - mathlib_instructions: instruction count for the mathlib test (or None)
    """
    checker_name = checker["name"]

    accept_correct = 0
    accept_wrong = 0
    accept_declined = 0
    accept_total = 0
    reject_correct = 0
    reject_wrong = 0
    reject_declined = 0
    reject_total = 0
    either_correct = 0
    either_declined = 0
    declined_count = 0
    mathlib_time = None
    mathlib_cpu_time = None
    mathlib_max_rss = None
    mathlib_instructions = 0

    for test in tests:
        test_name = test["name"]
        expected_outcome = test.get("outcome")

        key = (checker_name, test_name)
        result = results.get(key)

        if result is None:
            continue

        status = result.get("status")

        # Track mathlib performance metrics only if the test was accepted
        if test_name == "mathlib" and status == "accepted":
            mathlib_time = result.get("wall_time")
            mathlib_cpu_time = result.get("cpu_time")
            mathlib_max_rss = result.get("max_rss")
            mathlib_instructions = result.get("instructions", 0) or 0

        # Count declined, error and timed out tests
        # Errors don't make any assertion about correctness, so treat them like declines
        if status in ("declined", "error", "timeout"):
            declined_count += 1
            if expected_outcome == "accept":
                accept_declined += 1
            elif expected_outcome == "reject":
                reject_declined += 1
            elif expected_outcome == "either":
                either_declined += 1
            continue

        # 'either' tests have no settled expected outcome, so they are excluded
        # from the completeness and soundness columns (neither behaviour counts).
        if expected_outcome == "either":
            either_correct += 1
            continue

        if expected_outcome == "accept":
            accept_total += 1
            if status == "accepted":
                accept_correct += 1
            else:
                accept_wrong += 1
        elif expected_outcome == "reject":
            reject_total += 1
            if status == "rejected":
                reject_correct += 1
            else:
                reject_wrong += 1

    return {
        "accept_correct": accept_correct,
        "accept_wrong": accept_wrong,
        "accept_declined": accept_declined,
        "accept_total": accept_total,
        "reject_correct": reject_correct,
        "reject_wrong": reject_wrong,
        "reject_declined": reject_declined,
        "reject_total": reject_total,
        "either_correct": either_correct,
        "either_declined": either_declined,
        "declined_count": declined_count,
        "mathlib_time": mathlib_time,
        "mathlib_cpu_time": mathlib_cpu_time,
        "mathlib_max_rss": mathlib_max_rss,
        "mathlib_instructions": mathlib_instructions,
    }


def get_build_metadata() -> dict:
    """Get build metadata including timestamp, git revision, and GitHub action info."""
    metadata = {
        "timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC"),
        "git_revision": None,
        "git_revision_short": None,
        "github_url": None,
        "github_action_url": None,
        # Round metadata, filled in by build-site from its --round/--doi/
        # --zenodo-deposition options. A build without a round name is the
        # ongoing round ("Round in progress"); only the release-round
        # workflow names a round and gives it a DOI.
        "round": None,
        "doi": None,
        "zenodo_deposition": None,
    }

    # Get git revision
    try:
        result = run_cmd(["git", "rev-parse", "HEAD"], capture_output=True)
        if result.returncode == 0:
            git_revision = result.stdout.strip()
            metadata["git_revision"] = git_revision
            metadata["git_revision_short"] = git_revision[:8]
            # Build GitHub URL (assuming GitHub)
            try:
                remote_result = run_cmd(["git", "remote", "get-url", "origin"], capture_output=True)
                if remote_result.returncode == 0:
                    remote_url = remote_result.stdout.strip()
                    # Convert git URL to GitHub web URL
                    if "github.com" in remote_url:
                        if remote_url.startswith("git@"):
                            # Convert git@github.com:user/repo.git to https://github.com/user/repo
                            repo_path = remote_url.split(":")[-1].replace(".git", "")
                            metadata["github_url"] = f"https://github.com/{repo_path}/commit/{git_revision}"
                        elif remote_url.startswith("https://"):
                            repo_path = remote_url.replace("https://github.com/", "").replace(".git", "")
                            metadata["github_url"] = f"https://github.com/{repo_path}/commit/{git_revision}"
            except Exception:
                pass
    except Exception:
        pass

    # Get GitHub Action info from environment variables
    github_server = os.environ.get("GITHUB_SERVER_URL")
    github_repo = os.environ.get("GITHUB_REPOSITORY")
    github_run_id = os.environ.get("GITHUB_RUN_ID")

    if github_server and github_repo and github_run_id:
        metadata["github_run_id"] = github_run_id
        metadata["github_action_url"] = f"{github_server}/{github_repo}/actions/runs/{github_run_id}"

    return metadata


def generate_source_links(config: dict, config_type: str, git_revision: str | None = None) -> dict:
    """Generate Declaration and Source links for a test or checker configuration.

    Args:
        config: Test or checker configuration dict
        config_type: "tests" or "checkers"
        git_revision: Git revision for GitHub links

    Returns dict with:
        declaration_url: Link to the YAML file in GitHub
        source_url: Link to the source (either URL or local dir in GitHub)
    """
    links = {
        "declaration_url": None,
        "source_url": None,
    }

    if not git_revision:
        return links

    # Generate declaration URL (YAML file in GitHub)
    declaration_path = f"{config_type}/{config['name']}.yaml"
    links["declaration_url"] = f"{REPO_URL}/blob/{git_revision}/{declaration_path}"

    # Generate source URL
    url = config.get("url")
    local_dir = config.get("dir")
    leanfile = config.get("leanfile")
    rev = config.get("rev")

    if url:
        # External repository - check if it's a GitHub URL and we have a rev
        if rev and "github.com" in url:
            # Convert repository URL to tree/commit URL
            if url.endswith(".git"):
                repo_url = url[:-4]  # Remove .git suffix
            else:
                repo_url = url
            links["source_url"] = f"{repo_url}/tree/{rev}"
        else:
            # Use the repository URL as-is
            links["source_url"] = url
    elif local_dir:
        # Local directory in this repository
        if config_type == "checkers":
            source_path = f"checkers/{local_dir}"
        else:
            source_path = local_dir
        links["source_url"] = f"{REPO_URL}/tree/{git_revision}/{source_path}"
    elif leanfile:
        # Lean file in this repository
        links["source_url"] = f"{REPO_URL}/blob/{git_revision}/{leanfile}"

    return links


def create_test_tarball(tests: list, output_dir: Path) -> dict:
    """Create a tarball containing test files, organized by expected outcome.

    Returns dict with tarball_size (in bytes), good_count, and bad_count.
    """
    import tarfile

    tarball_path = output_dir / "lean-arena-tests.tar.gz"

    good_count = 0
    bad_count = 0

    # Cached exports are symbolic links into the cache (see `build-test --cache`)
    with tarfile.open(tarball_path, "w:gz", dereference=True) as tar:
        for test in tests:
            # Skip tests larger than the size limit
            if test.get("size", 0) > TEST_SIZE_LIMIT:
                continue

            # Use the file path from test data (may be absent for tests whose
            # stats came from a CI artifact without the .ndjson file)
            test_file = test.get("file")
            if test_file is None or not test_file.exists():
                continue

            outcome = test.get("outcome", "unknown")
            if outcome == "accept":
                subdir = "good"
                good_count += 1
            elif outcome == "reject":
                subdir = "bad"
                bad_count += 1
            else:
                # 'either' (and any unclassified) tests have no expected good/bad
                # bucket, so they are not included in the downloadable tarball.
                continue

            # Add file to tarball with appropriate subdirectory
            arcname = f"{subdir}/{test['name']}.ndjson"
            tar.add(test_file, arcname=arcname)

    # Get tarball size
    tarball_size = tarball_path.stat().st_size if tarball_path.exists() else 0

    return {
        "tarball_size": tarball_size,
        "good_count": good_count,
        "bad_count": bad_count
    }


def tarball_info_from_file(tarball_path: Path) -> dict:
    """Derive tarball statistics (as returned by create_test_tarball) from an
    existing tarball file."""
    import tarfile

    good_count = 0
    bad_count = 0
    with tarfile.open(tarball_path, "r:gz") as tar:
        for member in tar:
            if member.name.startswith("good/"):
                good_count += 1
            elif member.name.startswith("bad/"):
                bad_count += 1

    return {
        "tarball_size": tarball_path.stat().st_size,
        "good_count": good_count,
        "bad_count": bad_count
    }


def cmd_build_tarball(args: argparse.Namespace) -> int:
    """Handle the build-tarball command."""
    output_dir = Path(args.outdir)
    output_dir.mkdir(parents=True, exist_ok=True)
    tests = load_tests()
    tarball_info = create_test_tarball(tests, output_dir)
    print(f"Created {output_dir / 'lean-arena-tests.tar.gz'} "
          f"({tarball_info['good_count']} good tests, {tarball_info['bad_count']} bad tests, "
          f"{format_memory(tarball_info['tarball_size'])})")
    return 0


def result_virtual_time(result: dict, instructions_per_second: float) -> float:
    """Virtual CPU time of a result: derived from the instruction count if
    available, falling back to the measured CPU time."""
    instructions = result.get("instructions") or 0
    if instructions > 0 and instructions_per_second > 0:
        return instructions / instructions_per_second
    return result.get("cpu_time") or 0


def format_perf_tooltip(virtual_time: float | None = None, instructions: int = 0,
                        wall_time: float | None = None, prefix: str | None = None) -> str:
    """Tooltip text for a cell showing a performance figure, spelling out the
    numbers behind it: the virtual CPU time, the instruction count it is
    derived from, and the measured wall clock time. Numbers that are unknown
    (or not interesting, such as the virtual time in a cell that shows it
    already) are left out."""
    parts = [prefix] if prefix else []
    if virtual_time:
        parts.append(f"virtual time: {format_duration(virtual_time)}")
    if instructions:
        parts.append(f"instructions: {format_instructions(instructions)}")
    if wall_time:
        parts.append(f"wall time: {format_duration(wall_time)}")
    return "\n".join(parts)


def result_perf_tooltip(result: dict, instructions_per_second: float,
                        virtual_time: bool = False, prefix: str | None = None) -> str:
    """Tooltip for a cell showing a performance figure of a single result.
    Cells that display the virtual time itself pass virtual_time=False; cells
    that show a relative figure pass virtual_time=True to include it."""
    return format_perf_tooltip(
        result_virtual_time(result, instructions_per_second) if virtual_time else None,
        result.get("instructions") or 0,
        result.get("wall_time"),
        prefix,
    )


def outcome_matches(expected: str | None, status: str | None) -> bool:
    """Whether a checker's result is the outcome the test expects.

    Performance is only comparable between checkers that agree on the outcome,
    for rejections as much as for acceptances: a checker that rejects a test
    the moment it should has done the work the test measures. Tests with
    outcome 'either' have no settled expectation and never match.
    """
    return ((expected == "accept" and status == "accepted")
            or (expected == "reject" and status == "rejected"))


def group_rows(members: list, name_of) -> list[dict]:
    """Group a list of table rows by test group for collapsible display.

    Members whose test name has a directory component (e.g. "perf/app-lam")
    are grouped by its first component. Returns a list of row dicts: first
    {"is_group": False, "member": m} for the ungrouped members, then, at the
    end of the table, {"is_group": True, "name": g, "members": [...]} for
    each group.
    """
    rows = []
    trailing_rows = []
    groups = {}
    for member in members:
        name = name_of(member)
        if "/" not in name:
            rows.append({"is_group": False, "member": member})
            continue
        group_name = name.split("/", 1)[0]
        if group_name not in groups:
            groups[group_name] = {"is_group": True, "name": group_name, "members": []}
            trailing_rows.append(groups[group_name])
        groups[group_name]["members"].append(member)
    return rows + trailing_rows


def summarize_correctness(result_list: list[dict]) -> dict:
    """Tally the correctness of a list of results (for group summary rows).

    Errors are counted as declined, matching the scoring elsewhere.
    """
    counts = {"present": 0, "correct": 0, "incorrect": 0, "unsound": 0,
              "incomplete": 0, "declined": 0, "either": 0}
    for result in result_list:
        if result is None:
            continue
        counts["present"] += 1
        correctness = result.get("correctness", "error")
        if correctness == "error":
            correctness = "declined"
        counts[correctness] = counts.get(correctness, 0) + 1
        # Split wrong answers by direction: accepting what should have been
        # rejected is unsound, rejecting what should have been accepted is
        # merely incomplete
        if correctness == "incorrect":
            if result.get("status") == "accepted":
                counts["unsound"] += 1
            else:
                counts["incomplete"] += 1
    # Scored tests: those that count towards completeness/soundness plus declines
    counts["scored"] = counts["correct"] + counts["incorrect"] + counts["declined"]
    return counts


def collect_results_data() -> dict:
    """Collect checkers, tests, results and build metadata into a single
    JSON-serializable structure.

    This is the content of the published results.json file, and also the data
    the website is rendered from, so it is a complete description of the
    site's data.
    """
    checkers = load_checkers()
    tests = load_tests()
    results = load_results()

    # The commit date of a checker is recorded with its results (see
    # `cmd_run_checker`); take it from those of its current source.
    for checker in checkers:
        checker_hash = source_hash(checker, "checkers")
        checker["commit_date"] = next(
            (result["checker_commit_date"] for result in results.values()
             if result["checker"] == checker["name"]
             and result.get("checker_hash") == checker_hash
             and result.get("checker_commit_date")),
            None,
        )

    return {
        "meta": get_build_metadata(),
        "checkers": [
            {k: v for k, v in checker.items() if k != "_file"}
            for checker in checkers
        ],
        "tests": [
            # The local .ndjson path is not meaningful outside this checkout
            {k: v for k, v in test.items() if k != "file"}
            for test in tests
        ],
        "results": [results[key] for key in sorted(results)],
    }


def cmd_write_results(args: argparse.Namespace) -> int:
    """Handle the write-results command."""
    out_file = Path(args.out)
    out_file.parent.mkdir(parents=True, exist_ok=True)
    data = collect_results_data()
    with open(out_file, "w") as f:
        json.dump(data, f, indent=2)
    print(f"Wrote {out_file} ({len(data['checkers'])} checkers, {len(data['tests'])} tests, {len(data['results'])} results)")
    return 0


def cmd_build_rounds_index(args: argparse.Namespace) -> int:
    """Handle the build-rounds-index command.

    Renders /round/index.html from the rounds already unpacked into the output
    directory, one subdirectory per round. Everything shown is read from each
    round's own results.json, so adding a round needs no changes here and the
    archived rounds stay the single source of truth about themselves.
    """
    rounds_dir = Path(args.outdir)
    if not rounds_dir.is_dir():
        print(f"Rounds directory not found: {rounds_dir}")
        return 1

    rounds = []
    for round_dir in sorted(rounds_dir.iterdir()):
        if not round_dir.is_dir():
            continue
        results_file = round_dir / "results.json"
        if not results_file.exists():
            print(f"Error: {round_dir} has no results.json")
            return 1
        with open(results_file, "r") as f:
            data = json.load(f)
        meta = data.get("meta", {})
        name = meta.get("round") or round_dir.name
        if name != round_dir.name:
            print(f"Error: {results_file} is for round {name}, but sits in {round_dir.name}/")
            return 1
        tarball = round_dir / "lean-arena-tests.tar.gz"
        rounds.append({
            "name": name,
            "timestamp": meta.get("timestamp"),
            "doi": meta.get("doi"),
            "release_url": meta.get("release_url",
                                    f"{REPO_URL}/releases/tag/{ROUND_TAG_PREFIX}{name}"),
            "git_revision": meta.get("git_revision"),
            "git_revision_short": meta.get("git_revision_short"),
            "github_url": meta.get("github_url"),
            "checker_count": len(data.get("checkers", [])),
            "test_count": len(data.get("tests", [])),
            "results_json_size": results_file.stat().st_size,
            "tarball_size": tarball.stat().st_size if tarball.exists() else None,
        })

    # Newest round first
    rounds.sort(key=lambda r: r["name"], reverse=True)

    templates_dir = get_project_root() / "templates"
    env = make_template_env(templates_dir)
    template = env.get_template("rounds.html")
    output_file = rounds_dir / "index.html"
    template.stream({
        "rounds": rounds,
        "format_memory": format_memory,
        "build_info": get_build_metadata(),
        # /round/index.html sits one level below the site root
        "root_path": "../",
    }).dump(str(output_file))
    print(f"Generated: {output_file} ({len(rounds)} rounds)")
    return 0


# The multiple test whose subtests are also rendered as the tutorial page
TUTORIAL_TEST = "tutorial"


def multiple_test_parent(test: dict) -> str | None:
    """The `multiple` test that a subtest comes from, or None for other tests.

    A subtest is named <test>/<subtest> and comes from the YAML file of
    <test>.
    """
    yaml_file = test.get("yaml_file") or ""
    parent = yaml_file.removeprefix("tests/").removesuffix(".yaml")
    if parent and test["name"].startswith(parent + "/"):
        return parent
    return None


def run_page(test: dict) -> tuple[str, str | None]:
    """The run page (below run/<checker>/) and the anchor on it, if any, with
    the details of the run of a checker on this test.

    The subtests of a `multiple` test share one page, with an anchor each.
    """
    parent = multiple_test_parent(test)
    if parent is None:
        return test["name"], None
    return parent, "test-" + test["name"][len(parent) + 1:]


def make_template_env(templates_dir: Path) -> Environment:
    """Create the Jinja environment used for all rendered pages.

    Pages locate their assets through the `root_path` context variable (the
    relative path from the page to the site root), so that the whole site
    stays relocatable and can be unpacked under /round/<name>/.
    """
    env = Environment(
        loader=FileSystemLoader(templates_dir),
        autoescape=select_autoescape(),
    )
    env.globals["rounds_url"] = ROUNDS_URL
    env.globals["format_perf_tooltip"] = format_perf_tooltip
    env.globals["result_perf_tooltip"] = result_perf_tooltip
    env.globals["languages"] = LANGUAGES
    return env


def cmd_build_site(args: argparse.Namespace) -> int:
    """Handle the build-site command."""
    output_dir = Path(args.outdir)
    output_dir.mkdir(parents=True, exist_ok=True)

    templates_dir = get_project_root() / "templates"
    if not templates_dir.exists():
        print(f"Templates directory not found: {templates_dir}")
        return 1

    env = make_template_env(templates_dir)
    env.globals["format_relative_perf"] = format_relative_perf
    env.globals["outcome_matches"] = outcome_matches

    # The site is rendered from the results.json data structure, either read
    # from a previously written file (--results) or collected now.
    if args.results:
        with open(args.results, "r") as f:
            results_data = json.load(f)
    else:
        results_data = collect_results_data()

    # Stamp the round this build belongs to into the metadata, so that
    # results.json is self-describing and the round index can be built from
    # the results.json files of the individual rounds alone.
    meta = results_data.setdefault("meta", {})
    for key in ("round", "doi", "zenodo_deposition"):
        meta.setdefault(key, None)
    if args.round:
        meta["round"] = args.round
    if args.doi:
        meta["doi"] = args.doi
    if args.zenodo_deposition:
        meta["zenodo_deposition"] = int(args.zenodo_deposition)
    if meta["round"]:
        # The tag is passed in rather than derived: a test round is released
        # under test-round-<name>, so reconstructing it from the round name
        # would point at a release that does not exist.
        tag = args.tag or f"{ROUND_TAG_PREFIX}{meta['round']}"
        meta["release_url"] = f"{REPO_URL}/releases/tag/{tag}"

    # Publish the raw data alongside the site
    results_json_file = output_dir / "results.json"
    with open(results_json_file, "w") as f:
        json.dump(results_data, f, indent=2)
    results_json_info = {"size": results_json_file.stat().st_size}
    print(f"Generated: {results_json_file}")

    checkers = results_data["checkers"]
    tests = results_data["tests"]
    results = {(r["checker"], r["test"]): r for r in results_data["results"]}
    build_info = results_data.get("meta", {})

    # Attach local .ndjson file paths where available (needed for the test
    # tarball; deliberately not part of results.json)
    test_files = {test["name"]: test.get("file") for test in load_tests()}
    for test in tests:
        test["file"] = test_files.get(test["name"])

    # Links, relative to the site root, to the run of a checker on a test, and
    # to a test's section on the tutorial page
    tests_by_name = {test["name"]: test for test in tests}

    def run_href(checker_name: str, test_name: str) -> str:
        page, anchor = run_page(tests_by_name[test_name])
        return f"run/{checker_name}/{page}/" + (f"#{anchor}" if anchor else "")

    def tutorial_href(test_name: str) -> str | None:
        test = tests_by_name.get(test_name)
        if test is None or multiple_test_parent(test) != TUTORIAL_TEST:
            return None
        return f"tutorial/#test-{test_name[len(TUTORIAL_TEST) + 1:]}"

    env.globals["run_href"] = run_href
    env.globals["tutorial_href"] = tutorial_href

    # Calculate global instructions per second from results with both cpu_time and instructions
    total_instructions = 0
    total_cpu_time = 0
    instruction_samples = 0

    for result in results.values():
        cpu_time = result.get("cpu_time", 0)
        instructions = result.get("instructions", 0)
        if cpu_time > 0 and instructions > 0:
            total_instructions += instructions
            total_cpu_time += cpu_time
            instruction_samples += 1

    # Calculate observed instructions per second and report it
    if total_cpu_time > 0 and instruction_samples > 0:
        observed_instructions_per_second = total_instructions / total_cpu_time
        print(f"Observed conversion rate: {format_unitless(observed_instructions_per_second)}inst/s from {instruction_samples} samples")
    else:
        observed_instructions_per_second = 0
        print("No instruction count measurements available for conversion rate calculation")

    # Use fixed hardcoded conversion rate of 6 Ginst/s
    instructions_per_second = 6_000_000_000  # 6 billion instructions per second

    # For perf-compared tests, mark the fastest checker (bg-perf-best) and
    # those at least 10% faster than the official checker (bg-perf-good);
    # shown as cell backgrounds on the index page
    for test in tests:
        if not test.get("compare-perf"):
            continue
        times = {}
        for checker in checkers:
            result = results.get((checker["name"], test["name"]))
            if result and outcome_matches(test.get("outcome"), result.get("status")):
                time = result_virtual_time(result, instructions_per_second)
                if time > 0:
                    times[checker["name"]] = time
        if not times:
            continue
        best = min(times, key=times.get)
        official_time = times.get("official")
        for name, time in times.items():
            if name == "official":
                continue
            if name == best:
                results[(name, test["name"])]["perf_highlight"] = "bg-perf-best"
            elif official_time and time < 0.9 * official_time:
                results[(name, test["name"])]["perf_highlight"] = "bg-perf-good"

    # Compute stats for each checker
    for checker in checkers:
        checker["stats"] = compute_checker_stats(checker, tests, results)

    # Sort checkers by the specified criteria:
    # 1. Number of bad tests not rejected (ascending - giving a bad response to a
    #    negative test is the worst failure)
    # 2. Number of good (non-declined) tests not accepted (ascending - wrongly
    #    rejecting a good test is a serious bug; declines don't count here)
    # 3. Instruction count for processing mathlib (ascending, with None/0 values
    #    last - checkers that cope with mathlib rank on top, sorted by speed,
    #    others below)
    # 4. Number of tests declined (ascending - a final tie-breaker; serious
    #    checkers may decline less important tests without being penalized)
    def sort_key(checker):
        stats = checker["stats"]
        bad_not_rejected = stats["reject_total"] - stats["reject_correct"]  # Should be low
        good_not_accepted = stats["accept_total"] - stats["accept_correct"]  # Should be low
        declined_count = stats["declined_count"]  # Should be low
        mathlib_instructions = stats["mathlib_instructions"]

        # For mathlib_instructions: None/0 values should be treated as infinity (sort last)
        instructions_sort_key = mathlib_instructions if mathlib_instructions and mathlib_instructions > 0 else float('inf')

        return (bad_not_rejected, good_not_accepted, instructions_sort_key, declined_count)

    checkers.sort(key=sort_key)

    # Group tests (e.g. perf/, tutorial/) into collapsible table rows, with
    # per-checker summary statistics for the group summary row
    test_rows = group_rows(tests, lambda test: test["name"])
    for row in test_rows:
        if not row["is_group"]:
            continue
        row["count"] = len(row["members"])
        row["size"] = sum(test.get("size", 0) for test in row["members"])
        row["size_str"] = format_memory(row["size"])
        row["checker_stats"] = {
            checker["name"]: summarize_correctness(
                [results.get((checker["name"], test["name"])) for test in row["members"]]
            )
            for checker in checkers
        }

    # Create the test tarball, or take a pre-built one (see build-tarball)
    tarball_file = output_dir / "lean-arena-tests.tar.gz"
    if args.tarball:
        tarball_src = Path(args.tarball)
        if tarball_src.resolve() != tarball_file.resolve():
            shutil.copy2(tarball_src, tarball_file)
        tarball_info = tarball_info_from_file(tarball_file)
    else:
        tarball_info = create_test_tarball(tests, output_dir)

    # Build context data
    data = {
        "tests": tests,
        "test_rows": test_rows,
        "checkers": checkers,
        "test_results": results,  # Pass results dict with (checker, test) keys
        "format_duration": format_duration,
        "format_memory": format_memory,
        "format_instructions": format_instructions,
        "format_unitless": format_unitless,
        "convert_instructions_to_time": convert_instructions_to_time,
        "instructions_per_second": instructions_per_second,
        "build_info": build_info,
        "tarball_info": tarball_info,
        "results_json_info": results_json_info,
        "root_path": "",
    }

    # Render index.html
    try:
        template = env.get_template("index.html")
        output_file = output_dir / "index.html"
        template.stream(data).dump(str(output_file))
        print(f"Generated: {output_file}")
    except Exception as e:
        print(f"Error rendering template: {e}")
        return 1

    # Generate per-checker pages
    try:
        checker_template = env.get_template("checker.html")
        for checker in checkers:
            checker_dir = output_dir / "checker" / checker["name"]
            checker_dir.mkdir(parents=True, exist_ok=True)

            # Generate checker links
            checker_links = generate_source_links(checker, "checkers", build_info.get("git_revision"))

            # Gather results for this checker
            checker_results = []
            for test in tests:
                key = (checker["name"], test["name"])
                if key in results:
                    result = results[key].copy()
                    result["expected"] = test.get("outcome")
                    # Add test stats (test object contains all stats data)
                    result["test_stats"] = {k: v for k, v in test.items() if k not in ["name", "file"]}

                    # Add official checker results for comparison (if available)
                    official_key = ("official", test["name"])
                    official_result = results.get(official_key)
                    result["official"] = official_result

                    checker_results.append(result)

            # Sort checker results by name (alphabetical order)
            checker_results.sort(key=lambda result: result.get("test", ""))

            # Group tests (e.g. perf/, tutorial/) into collapsible table rows
            result_rows = group_rows(checker_results, lambda result: result["test"])
            for row in result_rows:
                if not row["is_group"]:
                    continue
                row["count"] = len(row["members"])
                row.update(summarize_correctness(row["members"]))
                row["time_sum"] = sum(result_virtual_time(r, instructions_per_second) for r in row["members"])
                row["instructions_sum"] = sum(r.get("instructions") or 0 for r in row["members"])
                row["wall_time_sum"] = sum(r.get("wall_time") or 0 for r in row["members"])
                row["rss_max"] = max(r.get("max_rss") or 0 for r in row["members"])
                # Overall performance relative to the official checker, summed
                # over the perf-compared tests where both checkers gave the
                # expected outcome
                own_time = 0.0
                own_instructions = 0
                own_wall_time = 0.0
                official_time = 0.0
                for r in row["members"]:
                    official = r.get("official")
                    if (r.get("test_stats", {}).get("compare-perf")
                            and outcome_matches(r.get("expected"), r.get("status"))
                            and official
                            and outcome_matches(r.get("expected"), official.get("status"))):
                        own_time += result_virtual_time(r, instructions_per_second)
                        own_instructions += r.get("instructions") or 0
                        own_wall_time += r.get("wall_time") or 0
                        official_time += result_virtual_time(official, instructions_per_second)
                row["perf_time_sum"] = own_time
                row["perf_instructions_sum"] = own_instructions
                row["perf_wall_time_sum"] = own_wall_time
                # The official checker is the baseline, so not compared to itself
                if checker["name"] != "official" and official_time > 0 and own_time > 0:
                    row["relative_perf"] = format_relative_perf(own_time, official_time)
                else:
                    row["relative_perf"] = None

            # Create a copy of checker data with rendered description
            checker_with_rendered_desc = checker.copy()
            checker_with_rendered_desc["description"] = render_markdown(checker.get("description", ""))

            checker_data = {
                "checker": checker_with_rendered_desc,
                "checker_links": checker_links,
                "results": checker_results,
                "result_rows": result_rows,
                "format_duration": format_duration,
                "format_memory": format_memory,
                "format_instructions": format_instructions,
                "format_unitless": format_unitless,
                "convert_instructions_to_time": convert_instructions_to_time,
                "instructions_per_second": instructions_per_second,
                "build_info": build_info,
                "root_path": "../../",
            }

            output_file = checker_dir / "index.html"
            checker_template.stream(checker_data).dump(str(output_file))
            print(f"Generated: {output_file}")
    except Exception as e:
        print(f"Error rendering checker template: {e}")
        return 1

    # Generate per-test pages
    try:
        test_template = env.get_template("test.html")
        for test in tests:
            test_dir = output_dir / "test" / test["name"]
            test_dir.mkdir(parents=True, exist_ok=True)

            # Generate test links
            test_links = {
                "declaration_url": test.get("declaration_url"),
                "source_url": test.get("source_url")
            }

            # Gather results from all checkers for this test
            test_results = []
            for checker in checkers:
                key = (checker["name"], test["name"])
                if key in results:
                    result = results[key].copy()
                    result["checker"] = checker["name"]

                    # Add official checker results for comparison
                    official_key = ("official", test["name"])
                    official_result = results.get(official_key)
                    result["official"] = official_result

                    test_results.append(result)

            # Compute relative path to site root from test/name/index.html
            # e.g. "app-lam" -> "../../", "perf/app-lam" -> "../../../"
            depth = test["name"].count("/") + 2  # +2 for "test/" and trailing "/"
            root_path = "../" * depth

            test_data = {
                "test": test,
                "test_links": test_links,
                "test_description": render_markdown(test.get("description", "")),
                "results": test_results,
                "root_path": root_path,
                "format_duration": format_duration,
                "format_memory": format_memory,
                "format_instructions": format_instructions,
                "format_unitless": format_unitless,
                "convert_instructions_to_time": convert_instructions_to_time,
                "instructions_per_second": instructions_per_second,
                "build_info": build_info,
            }

            output_file = test_dir / "index.html"
            test_template.stream(test_data).dump(str(output_file))
            print(f"Generated: {output_file}")
    except Exception as e:
        print(f"Error rendering test template: {e}")
        return 1

    # Generate per-run pages with the details of the run of a checker on a
    # test; the subtests of a `multiple` test share one page
    try:
        run_template = env.get_template("run.html")
        pages: dict[str, list[dict]] = {}
        for test in tests:
            pages.setdefault(run_page(test)[0], []).append(test)
        for checker in checkers:
            checker_links = generate_source_links(checker, "checkers", build_info.get("git_revision"))
            for page, page_tests in pages.items():
                runs = [
                    {"test": test, "anchor": run_page(test)[1],
                     "result": results[(checker["name"], test["name"])]}
                    for test in page_tests
                    if (checker["name"], test["name"]) in results
                ]
                if not runs:
                    continue
                run_dir = output_dir / "run" / checker["name"] / page
                run_dir.mkdir(parents=True, exist_ok=True)
                # +3 for "run/", the checker and the trailing "/"
                root_path = "../" * (page.count("/") + 3)
                run_data = {
                    "checker": checker,
                    "checker_links": checker_links,
                    "page": page,
                    "runs": runs,
                    "root_path": root_path,
                    "format_duration": format_duration,
                    "format_memory": format_memory,
                    "format_unitless": format_unitless,
                    "build_info": build_info,
                }
                run_template.stream(run_data).dump(str(run_dir / "index.html"))
        print(f"Generated: {output_dir / 'run'}/*/*/index.html")
    except Exception as e:
        print(f"Error rendering run template: {e}")
        return 1

    # Copy static files if they exist
    static_dir = templates_dir / "static"
    if static_dir.exists():
        shutil.copytree(static_dir, output_dir / "static", dirs_exist_ok=True)
        print(f"Copied static files to: {output_dir / 'static'}")

    print(f"\nSite built successfully in: {output_dir}")
    return 0


# =============================================================================
# CI support commands
# =============================================================================


def cmd_list_checkers(args: argparse.Namespace) -> int:
    """Handle the list-checkers command."""
    names = [checker["name"] for checker in load_checkers()]
    if args.json:
        print(json.dumps(names))
    else:
        for name in names:
            print(name)
    return 0


def cmd_ci_pack(args: argparse.Namespace) -> int:
    """Handle the ci-pack command.

    Stages the selected data, preserving project-relative paths:
    - --results: all result files from _results/
    - --test-stats: all test .stats.json files from _build/tests/
    """
    if not (args.results or args.test_stats):
        print("Error: nothing to stage; pass --results and/or --test-stats")
        return 1

    root = get_project_root()
    outdir = Path(args.outdir)

    files = []
    if args.results:
        results_dir = root / "_results"
        if results_dir.exists():
            files.extend(sorted(results_dir.glob("*.json")))

    if args.test_stats:
        tests_dir = root / "_build" / "tests"
        if tests_dir.exists():
            files.extend(sorted(tests_dir.rglob("*.stats.json")))

    for file in files:
        dest = outdir / file.relative_to(root)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(file, dest)

    print(f"Staged {len(files)} file(s) in {outdir}")
    return 0


def cmd_ci_merge(args: argparse.Namespace) -> int:
    """Handle the ci-merge command.

    Merges directories staged by ci-pack back into the project, copying each
    file to its project-relative location. A file that already exists (from a
    previous artifact or a local build) must be byte-identical; anything else
    indicates that the CI jobs did not build the same test data, and the merge
    fails.
    """
    root = get_project_root()
    copied = 0
    identical = 0
    conflicts = []

    for dir_str in args.dirs:
        artifact_dir = Path(dir_str)
        if not artifact_dir.is_dir():
            print(f"Error: Not a directory: {artifact_dir}")
            return 1
        for file in sorted(path for path in artifact_dir.rglob("*") if path.is_file()):
            rel = file.relative_to(artifact_dir)
            dest = root / rel
            if dest.exists():
                if filecmp.cmp(file, dest, shallow=False):
                    identical += 1
                else:
                    conflicts.append((rel, artifact_dir))
            else:
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(file, dest)
                copied += 1

    print(f"Merged {len(args.dirs)} artifact(s): {copied} file(s) copied, {identical} identical duplicate(s)")

    if conflicts:
        print("Error: The following files differ from an already present copy, but should be identical:")
        for rel, artifact_dir in conflicts:
            print(f"  {rel} (from {artifact_dir})")
        return 1

    return 0


def cmd_ci_select(args: argparse.Namespace) -> int:
    """Handle the ci-select command.

    Decides which checkers have to be run on which tests, given the results
    of an earlier run (as staged by `ci-pack --results`). An earlier result
    of a checker on a test is reused if the source hashes of both are
    unchanged (see `source_hash`). The results of the subtests of a
    `multiple` test are reused all together or not at all.

    The reused results are staged in --outdir, like `ci-pack` does, and the
    work left to do is printed to stdout as a JSON list of {"checker": name,
    "tests": "space-separated test names"} objects, for a CI job matrix. It
    is also staged, as _build/ci-select.json, so that what is staged is never
    empty.
    """
    checkers = load_checkers()
    tests = load_test_descriptions()
    if args.skip_ci:
        tests = [test for test in tests if not test.get("skip-on-ci", False)]
    test_hashes = {test["name"]: source_hash(test, "tests") for test in tests}

    # Earlier results by checker and (base) test
    previous: dict[tuple[str, str], list[tuple[Path, dict]]] = {}
    if args.previous:
        for file in sorted(Path(args.previous).rglob("*.json")):
            with open(file) as f:
                result = json.load(f)
            base_name = base_test_name(result["test"], test_hashes)
            if base_name is not None:
                previous.setdefault((result["checker"], base_name), []).append((file, result))

    outdir = Path(args.outdir)
    results_dir = outdir / "_results"
    results_dir.mkdir(parents=True, exist_ok=True)
    matrix = []
    reused = 0
    for checker in checkers:
        checker_hash = source_hash(checker, "checkers")
        todo = []
        for test_name, test_hash in test_hashes.items():
            earlier = previous.get((checker["name"], test_name), [])
            if earlier and all(
                result.get("checker_hash") == checker_hash and result.get("test_hash") == test_hash
                for _, result in earlier
            ):
                for file, _ in earlier:
                    shutil.copy2(file, results_dir / file.name)
                reused += 1
            else:
                todo.append(test_name)
        if todo:
            matrix.append({"checker": checker["name"], "tests": " ".join(todo)})
        print(f"{checker['name']}: {len(test_hashes) - len(todo)} test(s) reused, {len(todo)} to run", file=sys.stderr)

    (outdir / "_build").mkdir(parents=True, exist_ok=True)
    with open(outdir / "_build" / "ci-select.json", "w") as f:
        json.dump(matrix, f, indent=2)

    print(f"Reusing the results on {reused} of {len(checkers) * len(test_hashes)} (checker, test) pairs, "
          f"{len(matrix)} checker(s) left to run", file=sys.stderr)
    print(json.dumps(matrix))
    return 0


# =============================================================================
# Main entry point
# =============================================================================


def main() -> int:
    """Main entry point."""
    global VERBOSE

    parser = argparse.ArgumentParser(
        prog="lka",
        description="Lean Kernel Arena - Tool for managing Lean kernel tests and checkers",
    )
    parser.add_argument(
        "-v", "--verbose",
        action="store_true",
        help="Print commands being executed and their stats",
    )
    subparsers = parser.add_subparsers(dest="command", help="Available commands")

    # build-test command
    build_test_parser = subparsers.add_parser(
        "build-test",
        help="Build test files from test definitions",
    )
    build_test_parser.add_argument(
        "name",
        nargs="*",
        help="Names or glob patterns of the tests to build (default: all tests)",
    )
    build_test_parser.add_argument(
        "--skip-ci",
        action="store_true",
        help="Skip tests marked with 'skip-on-ci: true' in YAML",
    )
    build_test_parser.add_argument(
        "--skip-declined-by",
        metavar="CHECKER",
        help="Skip tests listed in the given checker's 'declines' field",
    )
    build_test_parser.add_argument(
        "--cache",
        nargs="?",
        const="",
        metavar="DIR",
        help="Take the exports of tests fetched at a pinned revision from the "
        "cache in DIR if present, and store them there otherwise (default DIR: "
        "$XDG_CACHE_HOME/lean-kernel-arena/tests)",
    )

    # build-checker command
    build_checker_parser = subparsers.add_parser(
        "build-checker",
        help="Build checkers from checker definitions",
    )
    build_checker_parser.add_argument(
        "name",
        nargs="?",
        help="Name or glob pattern of the checker to build (default: all checkers)",
    )

    # run command
    run_checker_parser = subparsers.add_parser(
        "run",
        help="Run checkers on tests",
    )
    run_checker_parser.add_argument(
        "--checker",
        help="Name or glob pattern of the checker to run (default: all checkers)",
    )
    run_checker_parser.add_argument(
        "--test",
        nargs="+",
        action="extend",
        metavar="TEST",
        help="Names or glob patterns of the tests to run; the name of a test "
        "with multiple subtests selects all of them (default: all built tests)",
    )

    # build-site command
    build_site_parser = subparsers.add_parser(
        "build-site",
        help="Build the website",
    )
    build_site_parser.add_argument(
        "--outdir",
        default="_out",
        help="Output directory for the website (default: _out)",
    )
    build_site_parser.add_argument(
        "--results",
        metavar="FILE",
        help="Render the site from a previously written results.json instead of collecting the data (see write-results)",
    )
    build_site_parser.add_argument(
        "--tarball",
        metavar="FILE",
        help="Use a pre-built test tarball instead of creating one (see build-tarball)",
    )
    build_site_parser.add_argument(
        "--round",
        metavar="NAME",
        help="Name of the round this build closes, e.g. 2026-10 (default: no round, i.e. the ongoing round)",
    )
    build_site_parser.add_argument(
        "--tag",
        help=f"Tag this round is released under (default: {ROUND_TAG_PREFIX}<round>)",
    )
    build_site_parser.add_argument(
        "--doi",
        help="DOI of this round, shown for citation (pre-reserved on Zenodo before the build)",
    )
    build_site_parser.add_argument(
        "--zenodo-deposition",
        metavar="ID",
        help="Zenodo deposition id of this round, recorded in results.json so the next round can be created as a new version of it",
    )

    # build-rounds-index command
    build_rounds_index_parser = subparsers.add_parser(
        "build-rounds-index",
        help="Build the index page listing all archived rounds",
    )
    build_rounds_index_parser.add_argument(
        "--outdir",
        default="_out/round",
        help="Directory holding the unpacked rounds, one subdirectory per round (default: _out/round)",
    )

    # build-tarball command
    build_tarball_parser = subparsers.add_parser(
        "build-tarball",
        help="Create the downloadable test tarball from the built tests",
    )
    build_tarball_parser.add_argument(
        "--outdir",
        default="_out",
        help="Output directory for the tarball (default: _out)",
    )

    # write-results command
    write_results_parser = subparsers.add_parser(
        "write-results",
        help="Write all checker/test metadata and results into a single results.json file",
    )
    write_results_parser.add_argument(
        "--out",
        default="_build/results.json",
        help="Output file (default: _build/results.json)",
    )

    # list-checkers command
    list_checkers_parser = subparsers.add_parser(
        "list-checkers",
        help="List all enabled checkers",
    )
    list_checkers_parser.add_argument(
        "--json",
        action="store_true",
        help="Output as a JSON array",
    )

    # ci-pack command
    ci_pack_parser = subparsers.add_parser(
        "ci-pack",
        help="Stage results and test metadata for upload as a CI artifact",
    )
    ci_pack_parser.add_argument(
        "--outdir",
        required=True,
        help="Directory to stage the files in",
    )
    ci_pack_parser.add_argument(
        "--results",
        action="store_true",
        help="Stage the result files from _results/",
    )
    ci_pack_parser.add_argument(
        "--test-stats",
        action="store_true",
        help="Stage the test .stats.json files from _build/tests/",
    )

    # ci-merge command
    ci_merge_parser = subparsers.add_parser(
        "ci-merge",
        help="Merge CI artifact directories (created by ci-pack) back into the project, checking that duplicate files are identical",
    )
    ci_merge_parser.add_argument(
        "dirs",
        nargs="+",
        help="Artifact directories to merge",
    )

    # ci-select command
    ci_select_parser = subparsers.add_parser(
        "ci-select",
        help="Decide which checkers to run on which tests in CI, reusing earlier results that are still valid",
    )
    ci_select_parser.add_argument(
        "--previous",
        metavar="DIR",
        help="Directory with the results of an earlier run, as staged by ci-pack --results",
    )
    ci_select_parser.add_argument(
        "--outdir",
        required=True,
        help="Directory to stage the reused results in",
    )
    ci_select_parser.add_argument(
        "--skip-ci",
        action="store_true",
        help="Leave out tests marked with 'skip-on-ci: true' in YAML",
    )

    args = parser.parse_args()

    # Set global verbose flag
    VERBOSE = args.verbose

    if args.command is None:
        parser.print_help()
        return 0

    if args.command == "build-test":
        return cmd_build_test(args)
    elif args.command == "build-checker":
        return cmd_build_checker(args)
    elif args.command == "run":
        return cmd_run_checker(args)
    elif args.command == "build-site":
        return cmd_build_site(args)
    elif args.command == "build-rounds-index":
        return cmd_build_rounds_index(args)
    elif args.command == "write-results":
        return cmd_write_results(args)
    elif args.command == "build-tarball":
        return cmd_build_tarball(args)
    elif args.command == "list-checkers":
        return cmd_list_checkers(args)
    elif args.command == "ci-pack":
        return cmd_ci_pack(args)
    elif args.command == "ci-merge":
        return cmd_ci_merge(args)
    elif args.command == "ci-select":
        return cmd_ci_select(args)
    else:
        parser.print_help()
        return 1


if __name__ == "__main__":
    sys.exit(main())
