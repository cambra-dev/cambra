#!/usr/bin/env python3
"""Measure compiler phases in isolated, resource-bounded processes."""
from __future__ import annotations

import argparse
import csv
import os
import platform
from pathlib import Path
import signal
import shutil
import subprocess
import sys
import tempfile
import time

from cases import Case, generate

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
FIELDS = (
    "revision", "platform", "arch", "case", "axis", "variant", "size", "phase", "trial",
    "status", "returncode",
    "load_ns", "compile_ns", "main_nodes", "instructions", "cpu_s", "wall_s",
    "peak_rss_mib", "observed_tree_rss_mib", "details",
)


GUARD_TIMEOUT_S = 120
MIB = 1024 * 1024


def budgets() -> dict[str, int]:
    with (HERE / "budgets.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    result = {r["case"]: int(r["max_rss_mib"]) for r in rows}
    if len(result) != len(rows) or any(b <= 0 for b in result.values()):
        raise ValueError("invalid compiler scaling budgets")
    return result


def platform_error() -> str | None:
    if sys.platform not in ("linux", "darwin") or not hasattr(os, "wait4"):
        return "compiler scaling requires Linux or macOS with os.wait4"
    if not hasattr(os, "waitstatus_to_exitcode"):
        return "compiler scaling requires Python 3.9 or later"
    if shutil.which("ps") is None:
        return "compiler scaling requires ps"
    return None


def peak_rss_bytes(maxrss: int, platform: str) -> int:
    # Linux reports KiB; Darwin reports bytes.
    if platform == "linux":
        return maxrss * 1024
    if platform == "darwin":
        return maxrss
    raise ValueError(f"unknown ru_maxrss units on {platform}")


def group_rss_kib(pgid: int) -> int:
    """Read simultaneous RSS of members of the compiler's process group."""
    output = subprocess.check_output(
        ["ps", "-A", "-o", "pgid=", "-o", "rss="], text=True, timeout=5,
        env=dict(os.environ, LC_ALL="C"),
    )
    rss = 0
    for line in output.splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[0] == str(pgid):
            rss += int(fields[1])
    return rss


def reap(process, options):
    pid, status, usage = os.wait4(process.pid, options)
    if pid:
        # wait4 reaps the child; do not let Popen poll or wait for it again.
        process.returncode = os.waitstatus_to_exitcode(status)
        return usage
    return None


def stop_group(process):
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    return reap(process, 0)


def wait_bounded(process, started, timeout_s, group_cap_kib):
    peak = 0
    next_sample = started
    try:
        while True:
            if (usage := reap(process, os.WNOHANG)) is not None:
                return usage, peak, None
            now = time.monotonic()
            if now >= started + timeout_s:
                return stop_group(process), peak, "timeout"
            if now >= next_sample:
                peak = max(peak, group_rss_kib(process.pid))
                if peak > group_cap_kib:
                    return stop_group(process), peak, "memory_cap"
                next_sample = now + 0.1
            time.sleep(0.025)
    finally:
        if process.returncode is None:
            stop_group(process)


def measure(case: Case, binary: Path, directory: Path, trial: int,
            budget_mib: int | None, cpu: int | None, perf_event: str | None) -> dict:
    prefix = directory / f"{case.name}-{trial}"
    out, err, perf = (prefix.with_suffix(f".{suffix}") for suffix in ("stdout", "stderr", "perf"))
    command = [str(binary), case.phase, str(case.file)]
    if perf_event:
        command = ["perf", "stat", "--no-big-num", "-x", ",", "-e", perf_event,
                   "-o", str(perf), "--", *command]
    if cpu is not None:
        command = ["taskset", "-c", str(cpu), *command]

    # The group cap is a sampled safety ceiling for simultaneous descendants
    # and measurement wrappers. Only wait4's high-water mark is budgeted.
    group_cap_mib = case.rss_mib if budget_mib is None else min(
        case.rss_mib, max(budget_mib + 64, 2 * budget_mib)
    )
    timeout_s = case.timeout_s if budget_mib is None else max(case.timeout_s, GUARD_TIMEOUT_S)
    env = dict(os.environ, LC_ALL="C", RUST_BACKTRACE="0")
    start = time.monotonic()
    with out.open("w") as stdout, err.open("w") as stderr:
        process = subprocess.Popen(command, stdout=stdout, stderr=stderr,
                                   env=env, start_new_session=True)
        usage, peak, stopped = wait_bounded(process, start, timeout_s, group_cap_mib * 1024)
    rc = process.returncode
    elapsed = time.monotonic() - start
    output = out.read_text(errors="replace").strip()
    errors = err.read_text(errors="replace").strip()
    row = dict(case=case.name, axis=case.axis, variant=case.variant, size=case.size,
               phase=case.phase, trial=trial, status=stopped or ("ok" if rc == 0 else
                                                               "diagnostic" if rc == 3 else "error"),
               returncode=rc, wall_s=round(elapsed, 3),
               observed_tree_rss_mib=round(peak / 1024, 1))

    rss = peak_rss_bytes(usage.ru_maxrss, sys.platform)
    row.update(peak_rss_mib=round(rss / MIB, 1),
               cpu_s=round(usage.ru_utime + usage.ru_stime, 3))
    if stopped == "timeout":
        row["details"] = f"wall timeout: {timeout_s} s"
    elif stopped == "memory_cap":
        row["details"] = f"process-group RSS cap: {group_cap_mib} MiB"
    if perf_event and perf.exists():
        for line in perf.read_text().splitlines():
            fields = line.split(",")
            if len(fields) >= 3 and fields[2] == perf_event:
                try:
                    row["instructions"] = int(fields[0])
                except ValueError:
                    pass

    if row["status"] == "ok":
        if case.phase != "check":
            try:
                load, compile_ns, nodes = map(int, output.splitlines()[-1].split("\t"))
                row.update(load_ns=load, compile_ns=compile_ns, main_nodes=nodes)
            except (ValueError, IndexError):
                row["status"] = "bad_output"
        if rss <= 0 or (perf_event and "instructions" not in row):
            row["status"] = "missing_measurement"
        if budget_mib is not None and row["status"] == "ok" and rss > budget_mib * MIB:
            row["status"] = "budget_exceeded"
            row["details"] = f"peak RSS budget: {budget_mib} MiB"

    if row["status"] != "ok" and not row.get("details"):
        row["details"] = (errors or output).replace("\n", " ")[:500]
    return row


def selected_cases(args, cases, guard):
    names = {c.name for c in cases}
    if missing := guard.keys() - names:
        raise ValueError(f"budgets name unknown cases: {sorted(missing)}")
    if len(names) != len(cases):
        raise ValueError("duplicate compiler scaling case name")
    if args.case and (missing := set(args.case) - names):
        raise ValueError(f"unknown cases: {sorted(missing)}")
    if args.axis and (missing := set(args.axis) - {c.axis for c in cases}):
        raise ValueError(f"unknown axes: {sorted(missing)}")
    selected = [c for c in cases if
                (args.tier == "all" or (c.name in guard if args.tier == "guard" else c.tier == args.tier))
                and (not args.axis or c.axis in args.axis)
                and (not args.case or c.name in args.case)]
    if args.case and (missing := set(args.case) - {c.name for c in selected}):
        raise ValueError(f"requested cases are outside the selected tier or axis: {sorted(missing)}")
    return selected


def run(args, directory):
    guard = budgets()
    cases = selected_cases(args, generate(REPO, directory), guard)
    if not cases:
        raise ValueError("no cases selected")
    if args.list:
        for case in cases:
            print(case.name)
        return 0

    logs = directory / "logs"
    logs.mkdir(exist_ok=True)
    with args.output.open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        failures = 0
        for trial in range(args.repeats):
            for case in cases:
                budget = guard[case.name] if args.tier == "guard" else None
                row = measure(case, args.binary, logs, trial, budget, args.cpu, args.perf_event)
                row.update(revision=args.revision, platform=sys.platform, arch=platform.machine())
                writer.writerow(row)
                f.flush()
                print(f"{case.name:<55} {row['status']:<20} "
                      f"{str(row.get('peak_rss_mib', '-')):>7} MiB "
                      f"{str(row.get('cpu_s', '-')):>7} CPU s", flush=True)
                if row["status"] != "ok":
                    failures += 1
                    if row.get("details"):
                        print(f"  {row['details']}", flush=True)
                    if args.tier == "guard" and row["status"] in ("timeout", "memory_cap"):
                        print("Guard stopped after reaching a safety cap.", flush=True)
                        return 1
    print(f"{len(cases) * args.repeats} measurements, {failures} non-successful")
    return int(failures > 0) if args.tier == "guard" or args.strict else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--revision", default=os.environ.get("GITHUB_SHA", ""),
                        help="commit ID of the executable, if known")
    parser.add_argument("--tier", choices=("guard", "core", "extended", "all"), default="guard")
    parser.add_argument("--axis", action="append")
    parser.add_argument("--case", action="append")
    parser.add_argument("--repeats", type=int, default=1)
    parser.add_argument("--cpu", type=int, help="pin the process to a Linux CPU")
    parser.add_argument("--perf-event", help="optional perf stat instruction event (e.g. instructions:u)")
    parser.add_argument("--output", type=Path, default=Path("compiler-scaling.tsv"))
    parser.add_argument("--data-dir", type=Path, help="retain generated programs and subprocess logs")
    parser.add_argument("--strict", action="store_true", help="fail on any unsuccessful exploratory case")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--check-platform", action="store_true", help="check measurement prerequisites")
    args = parser.parse_args()
    if args.check_platform:
        if reason := platform_error():
            print(reason, file=sys.stderr)
            return 1
        return 0
    if not args.list:
        if reason := platform_error():
            parser.error(reason)
        for option, executable in ((args.cpu, "taskset"), (args.perf_event, "perf")):
            if option is not None and (sys.platform != "linux" or shutil.which(executable) is None):
                parser.error(f"{executable} is required for this Linux-only option")
    if not args.list and (args.binary is None or not args.binary.is_file()):
        parser.error("--binary must name the built compiler-scaling executable")
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    if args.binary:
        args.binary = args.binary.resolve()
    try:
        if args.data_dir:
            args.data_dir.mkdir(parents=True, exist_ok=True)
            return run(args, args.data_dir.resolve())
        with tempfile.TemporaryDirectory(prefix="cambra-scaling-") as directory:
            return run(args, Path(directory))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    sys.exit(main())
