#!/usr/bin/env python3
"""Regression checks for the audit's independent-proof result contract."""

import importlib.util
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "audit_dataset", Path(__file__).resolve().parents[1] / "scripts" / "audit_dataset.py")
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)


class ProofReporting(unittest.TestCase):
    def test_empty_csv_ground_truth_is_absent(self):
        with tempfile.TemporaryDirectory() as directory:
            dataset = Path(directory) / "adapted.csv"
            dataset.write_text("x,\n")
            cases = audit.collect_cases([dataset], 64)
            self.assertEqual(len(cases), 1)
            self.assertNotIn("gt_expr", cases[0].data)

    def test_independent_replay_resolves_unknown_but_preserves_direct_result(self):
        direct = {"verdict": "unknown", "sample": {"status": "sampled"}}
        self.assertEqual(audit.combined_verdict(direct, {"status": "proved_compositional"}),
                         "proved_compositional")
        self.assertEqual(direct["verdict"], "unknown")

    def test_no_replay_never_promotes_an_unknown(self):
        self.assertEqual(audit.combined_verdict({"verdict": "unknown"}, {"status": "not_run"}),
                         "unknown")

    def test_refuted_edge_is_certificate_error_not_final_output_refutation(self):
        self.assertEqual(audit.combined_verdict({"verdict": "unknown"}, {"status": "refuted"}),
                         "error")

    def test_sample_counterexample_cannot_be_hidden_by_replay(self):
        direct = {"verdict": "unknown", "sample": {"status": "refuted"}}
        self.assertEqual(audit.combined_verdict(direct, {"status": "proved_compositional"}), "error")
        self.assertEqual(audit.combined_verdict(direct, {"status": "unknown"}), "refuted")

    def test_invalid_certificate_is_reported_even_when_direct_proof_succeeds(self):
        self.assertEqual(audit.combined_verdict({"verdict": "proved"}, {"status": "invalid_certificate"}),
                         "error")

    def test_proof_first_replay_skips_direct_smt(self):
        args = SimpleNamespace()
        with patch.object(audit, "checker_step", return_value={"status": "sampled"}) as check, \
             patch.object(audit, "replay_proof", return_value={"status": "proved_compositional"}):
            direct, replay, verdict = audit.proof_first_check(
                args, Path("o"), Path("c"), Path("p"), 64, Path("tmp"))
        self.assertEqual(verdict, "proved_compositional")
        self.assertEqual(direct["smt"]["status"], "not_run")
        self.assertEqual(replay["status"], "proved_compositional")
        self.assertEqual([call.args[-1] for call in check.call_args_list], ["sample"])

    def test_proof_first_sample_refutation_is_not_hidden(self):
        args = SimpleNamespace()
        with patch.object(audit, "checker_step", return_value={"status": "refuted"}) as check, \
             patch.object(audit, "replay_proof", return_value={"status": "unknown"}):
            direct, _, verdict = audit.proof_first_check(
                args, Path("o"), Path("c"), Path("p"), 64, Path("tmp"))
        self.assertEqual(verdict, "refuted")
        self.assertEqual(direct["smt"]["status"], "not_run")
        self.assertEqual(check.call_count, 1)

    def test_proof_first_invalid_certificate_is_error(self):
        args = SimpleNamespace()
        checks = [{"status": "sampled"}, {"status": "proved"}]
        with patch.object(audit, "checker_step", side_effect=checks) as check, \
             patch.object(audit, "replay_proof", return_value={"status": "invalid_certificate"}):
            direct, _, verdict = audit.proof_first_check(
                args, Path("o"), Path("c"), Path("p"), 64, Path("tmp"))
        self.assertEqual(direct["verdict"], "proved")
        self.assertEqual(verdict, "error")
        self.assertEqual(check.call_count, 2)

    def test_proof_first_inconclusive_replay_falls_back_to_smt(self):
        args = SimpleNamespace()
        checks = [{"status": "sampled"}, {"status": "proved"}]
        with patch.object(audit, "checker_step", side_effect=checks) as check, \
             patch.object(audit, "replay_proof", return_value={"status": "unknown"}):
            direct, _, verdict = audit.proof_first_check(
                args, Path("o"), Path("c"), Path("p"), 64, Path("tmp"))
        self.assertEqual(verdict, "proved")
        self.assertEqual(direct["smt"]["status"], "proved")
        self.assertEqual([call.args[-1] for call in check.call_args_list], ["sample", "smt"])

    def test_ground_truth_costs_only_uses_sample_without_smt(self):
        args = SimpleNamespace(ground_truth_costs_only=True, check_ground_truth=False)
        sample = {"status": "sampled", "input_costs": {"legacy": 3}}
        with patch.object(audit, "checker_step", return_value=sample) as check, \
             patch.object(audit, "check_pair") as pair:
            result = audit.ground_truth_check(args, Path("g"), Path("c"), 64, Path("tmp"))
        self.assertEqual(result["smt"]["status"], "not_run")
        self.assertEqual(result["sample"]["input_costs"]["legacy"], 3)
        check.assert_called_once()
        pair.assert_not_called()

    def test_summary_distinguishes_proof_routes_from_sample_agreement(self):
        rows = []
        for verdict in ("proved", "proved_compositional", "unknown", "sampled"):
            rows.append({"verdict": verdict, "size": {"relation": "strict_decrease"},
                         "synthesis_status": "ok", "wall_seconds": 0})
        summary = audit.summarize(rows, {}, True)
        self.assertEqual(summary["proved_strict_decreases"], 2)
        self.assertEqual(summary["direct_proved_strict_decreases"], 1)
        self.assertEqual(summary["compositional_proved_strict_decreases"], 1)
        self.assertEqual(summary["verdict_counts"]["unknown"], 1)

    def test_summary_reports_ground_truth_quality_and_compression(self):
        rows = [
            {"verdict": "proved", "size": {"relation": "strict_decrease"},
             "synthesis_status": "ok", "wall_seconds": 0,
             "costs": {"input": {"legacy": 20, "paper_ast": 24},
                       "output": {"legacy": 5, "paper_ast": 6},
                       "ground_truth": {"legacy": 4, "paper_ast": 6}}},
            {"verdict": "proved", "size": {"relation": "strict_decrease"},
             "synthesis_status": "ok", "wall_seconds": 0,
             "costs": {"input": {"legacy": 9, "paper_ast": 12},
                       "output": {"legacy": 3, "paper_ast": 4},
                       "ground_truth": {"legacy": 3, "paper_ast": 4}}},
        ]
        metrics = audit.summarize(rows, {}, True)["cost_metrics"]
        self.assertAlmostEqual(
            metrics["legacy"]["quality_output_over_ground_truth"]["arithmetic_mean"],
            1.125)
        self.assertAlmostEqual(
            metrics["legacy"]["compression_input_over_output"]["geometric_mean"],
            (12.0) ** 0.5)


if __name__ == "__main__":
    unittest.main()
