"""Regression checks for the per-query timing gate."""

import json
import unittest
from unittest.mock import patch

from check_planning_time import inventory, measure


class PlanningTimeTest(unittest.TestCase):
    @patch("check_planning_time.run_plan")
    def test_inventory_counts_only_enabled_cbo_rules(self, run):
        run.return_value = "\n".join("DSL_TRACE " + json.dumps({
            "kind": "rule_summary", "rule_hash": str(i), "rule_id": i,
            "policy_enabled": enabled, "placement": placement,
        }) for i, (enabled, placement) in enumerate([(True, "cbo"), (False, "cbo"), (True, "rbo")]))
        self.assertEqual(inventory(None, "join_search.policy"), {"0": 0})
        self.assertEqual(run.call_args.args[2]["policy"], "join_search.policy")

    @patch("check_planning_time.run_sql")
    def test_warmup_order_median_and_fallback(self, run):
        def check(dsl, optimizer="pg_orca"):
            plans = [{"Optimizer": optimizer, "Planning Time": t}
                     for t in [999, 0, dsl, 1, 1, dsl, dsl, 1, 1, dsl, 0, 100]]
            run.return_value = "\n".join(json.dumps([p]) for p in plans)
            return measure(None, "SELECT 1;", ["CXformCollapseGbAgg"])

        self.assertEqual(check(1)["status"], "pass")
        row = check(1.001)
        self.assertEqual(row["status"], "slower")
        self.assertEqual(row["samples_ms"]["native"], [1, 1, 1, 1, 100])
        self.assertEqual(check(0, None)["status"], "incomparable")
        with self.assertRaises(ValueError):
            check(None)


if __name__ == "__main__":
    unittest.main()
