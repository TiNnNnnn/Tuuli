"""Regression checks for the per-query timing gate."""

import json
import unittest
from unittest.mock import Mock, patch

from check_planning_time import inventory, measure


class PlanningTimeTest(unittest.TestCase):
    @patch("check_planning_time.run_plan")
    def test_inventory_counts_only_enabled_cbo_rules(self, run):
        run.return_value = "Optimizer: pg_orca\n" + "\n".join("DSL_TRACE " + json.dumps({
            "kind": "rule_summary", "rule_hash": str(i), "rule_id": i,
            "policy_enabled": enabled, "placement": placement,
        }) for i, (enabled, placement) in enumerate([(True, "cbo"), (False, "cbo"), (True, "rbo")]))
        self.assertEqual(inventory(None, "join_search.policy"), {"0": 0})
        self.assertEqual(run.call_args.args[2]["policy"], "join_search.policy")
        run.return_value = "Optimizer: PostgreSQL"
        with self.assertRaises(ValueError):
            inventory(None)

    @patch("check_planning_time.run_sql")
    def test_warmup_order_median_and_fallback(self, run):
        def check(dsl, optimizer="pg_orca", native_dphyper=False, dsl_dphyper=True):
            bundle = Mock()
            library = b"# syntax: v2\n"
            bundle.read_bytes.return_value = library
            seen = []

            def backend(args, sql, tuples_only):
                active = bundle.write_bytes.call_args.args[0]
                seen.append(active)
                self.assertEqual(bool(active), "enable_dsl_rule=on" in sql)
                enabled = dsl_dphyper if active else native_dphyper
                join = "on" if enabled else "off"
                self.assertIn(f"SET pg_orca.enable_dphyper={join};", sql)
                self.assertIn("SET pg_orca.dphyper_shadow=off;", sql)
                self.assertEqual(bool(active), "dsl_only_xforms='CXformCollapseGbAgg'" in sql)
                times = [dsl if active else 1] * (sql.count("EXPLAIN") - 1)
                if len(seen) == 4:
                    times[-1] = 100
                return "\n".join(json.dumps([{"Optimizer": optimizer, "Planning Time": t}])
                                 for t in [999, *times])

            run.side_effect = backend
            try:
                result = measure(None, "SELECT 1;", ["CXformCollapseGbAgg"], bundle,
                                 native_dphyper=native_dphyper, dsl_dphyper=dsl_dphyper)
            finally:
                bundle.write_bytes.assert_called_with(library)
            if result["status"] != "incomparable":
                self.assertEqual(seen, [b"", library, library, b""])
            return result

        self.assertEqual(check(1)["status"], "pass")
        self.assertEqual(check(1, native_dphyper=True)["status"], "pass")
        self.assertEqual(check(1, dsl_dphyper=False)["status"], "pass")
        row = check(1.001)
        self.assertEqual(row["status"], "slower")
        self.assertEqual(row["samples_ms"]["native"], [1, 1, 1, 1, 100])
        self.assertEqual(check(0, None)["status"], "incomparable")
        with self.assertRaises(ValueError):
            check(None)


if __name__ == "__main__":
    unittest.main()
