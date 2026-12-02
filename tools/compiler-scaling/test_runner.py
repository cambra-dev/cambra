from contextlib import redirect_stdout
from argparse import Namespace
import csv
import io
import os
import shlex
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cases import Case, generate
from compare import compare
from run import REPO, budgets, measure, peak_rss_bytes, platform_error, run


class Runner(unittest.TestCase):
    def test_case_names_are_unique_and_budgets_name_existing_cases(self):
        with tempfile.TemporaryDirectory() as directory:
            cases = generate(REPO, Path(directory))
        names = {c.name for c in cases}
        self.assertEqual(len(names), len(cases))
        self.assertTrue(budgets().keys() <= names)
        self.assertGreaterEqual(len({c.axis for c in cases if c.name in budgets()}), 15)

    def measure_program(self, source, budget=None, timeout=10, rss=64):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            file = directory / "program.cambra"
            file.touch()
            binary = directory / "driver"
            binary.write_text("#!/bin/sh\n" + source + "\n")
            os.chmod(binary, 0o755)
            case = Case("synthetic", "axis", "variant", 1, "infer", file, "core", timeout, rss)
            return measure(case, binary, directory, 0, budget, None, None)

    def test_peak_rss_units(self):
        self.assertEqual(peak_rss_bytes(1024, "linux"), 1024 * 1024)
        self.assertEqual(peak_rss_bytes(1024 * 1024, "darwin"), 1024 * 1024)
        with self.assertRaises(ValueError):
            peak_rss_bytes(1024, "unknown")

    def test_platform_support_is_explicit(self):
        with patch("run.sys.platform", "win32"):
            self.assertIsNotNone(platform_error())

    def test_success_has_metrics(self):
        row = self.measure_program("printf '4\\t5\\t6\\n'")
        self.assertEqual(row["status"], "ok")
        self.assertEqual(row["compile_ns"], 5)
        self.assertIn("peak_rss_mib", row)
        self.assertIn("cpu_s", row)

    def test_diagnostic_is_not_a_successful_measurement(self):
        row = self.measure_program("echo diagnostic >&2; exit 3")
        self.assertEqual(row["status"], "diagnostic")
        self.assertEqual(row["details"], "diagnostic")

    def test_successful_process_without_driver_output_fails(self):
        row = self.measure_program("echo bad-output")
        self.assertEqual(row["status"], "bad_output")

    def test_budget_exceeded_is_a_failure(self):
        code = 'a = bytearray(32 * 1024 * 1024); a[::4096] = b"x" * (len(a) // 4096); print("4\\t5\\t6")'
        row = self.measure_program("exec " + shlex.join([sys.executable, "-c", code]),
                                   budget=16, rss=128)
        self.assertEqual(row["status"], "budget_exceeded")

    def test_timeout_is_a_failure(self):
        row = self.measure_program("sleep 10", timeout=0.1)
        self.assertEqual(row["status"], "timeout")

    def test_guard_uses_the_longer_safety_timeout(self):
        with patch("run.GUARD_TIMEOUT_S", 0.2):
            row = self.measure_program("sleep 10", budget=128, timeout=0.01)
        self.assertEqual(row["status"], "timeout")
        self.assertEqual(row["details"], "wall timeout: 0.2 s")

    def test_memory_limit_counts_descendants(self):
        code = 'import time; a = bytearray(80 * 1024 * 1024); a[::4096] = b"x" * (len(a) // 4096); time.sleep(10)'
        row = self.measure_program(shlex.join([sys.executable, "-c", code]))
        self.assertEqual(row["status"], "memory_cap")

    def test_guard_stops_after_a_safety_cap(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            cases = [
                Case(name, "axis", "variant", 1, "infer", directory / name, "core", 1, 64)
                for name in ("first", "second")
            ]
            args = Namespace(tier="guard", axis=None, case=None, list=False, repeats=1,
                             output=directory / "result.tsv", binary=None, cpu=None,
                             perf_event=None, revision="", strict=False)
            with (patch("run.budgets", return_value={"first": 32, "second": 32}),
                  patch("run.generate", return_value=cases),
                  patch("run.measure", return_value={"case": "first", "status": "timeout"}) as m,
                  redirect_stdout(io.StringIO())):
                self.assertEqual(run(args, directory), 1)
                self.assertEqual(m.call_count, 1)
            with args.output.open() as f:
                self.assertEqual([r["case"] for r in csv.DictReader(f, delimiter="\t")], ["first"])

    def test_comparison_fails_on_regression_or_missing_measurement(self):
        old = {"a": [{"status": "ok", "peak_rss_mib": "100"}]}
        new = {"a": [{"status": "ok", "peak_rss_mib": "120"}]}
        with redirect_stdout(io.StringIO()):
            self.assertEqual(compare(old, new, {"peak_rss_mib": 1.10}), 1)
            self.assertEqual(compare(old, new, {"peak_rss_mib": 1.25}), 0)
            self.assertEqual(compare(old, new, {"instructions": 1.25}), 1)
            self.assertEqual(compare(old, {}, {}), 1)
            self.assertEqual(compare(old, {"a": [{"status": "diagnostic"}]}, {}), 1)
            zero = {"a": [{"status": "ok", "cpu_s": "0.0"}]}
            self.assertEqual(compare(zero, zero, {"cpu_s": 1.25}), 1)


if __name__ == "__main__":
    unittest.main()
