#!/usr/bin/env python3
"""Compare medians of repeated compiler measurements on the same machine."""
import argparse
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

METRICS = ("instructions", "cpu_s", "peak_rss_mib")


def read(path):
    cases = defaultdict(list)
    with path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            cases[row["case"]].append(row)
    return cases


def values(rows):
    return {
        metric: median(float(row[metric]) for row in rows)
        for metric in METRICS
        if all(row.get(metric) for row in rows)
    }


def compare(before, after, limits):
    failures = 0
    print(f"{'case':<55} {'instructions':>12} {'CPU time':>12} {'peak RSS':>12}")
    for case in sorted(before.keys() | after.keys()):
        old = before.get(case, [])
        new = after.get(case, [])
        if not old or not new:
            print(f"{case:<55} {'only baseline' if old else 'only candidate'}")
            failures += bool(old)
            continue
        if any(r["status"] != "ok" for r in old + new):
            old_status = {r["status"] for r in old}
            new_status = {r["status"] for r in new}
            print(f"{case:<55} {','.join(sorted(old_status))} -> {','.join(sorted(new_status))}")
            failures += old_status == {"ok"} and new_status != {"ok"}
            continue
        a, b = values(old), values(new)
        ratios = {m: b[m] / a[m] for m in METRICS if m in a and m in b and a[m] > 0}
        # A CPU time rounded to zero is not a denominator.
        cells = [f"{ratios[m]:.3f}x" if m in ratios else "-" for m in METRICS]
        regressed = [m for m, limit in limits.items() if m in ratios and ratios[m] > limit]
        missing = [m for m in limits if m not in ratios]
        failures += bool(regressed or missing)
        notes = []
        if regressed:
            notes.append("exceeded: " + ", ".join(regressed))
        if missing:
            notes.append("missing: " + ", ".join(missing))
        print(f"{case:<55} {cells[0]:>12} {cells[1]:>12} {cells[2]:>12}"
              + ("  " + "; ".join(notes) if notes else ""))
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--max-instructions-ratio", type=float)
    parser.add_argument("--max-cpu-ratio", type=float)
    parser.add_argument("--max-rss-ratio", type=float)
    args = parser.parse_args()
    limits = {m: limit for m, limit in zip(METRICS, (args.max_instructions_ratio,
                                                    args.max_cpu_ratio, args.max_rss_ratio))
              if limit is not None}
    if any(limit <= 0 for limit in limits.values()):
        parser.error("ratio limits must be positive")
    failures = compare(read(args.baseline), read(args.candidate), limits)
    return int(failures > 0)


if __name__ == "__main__":
    sys.exit(main())
