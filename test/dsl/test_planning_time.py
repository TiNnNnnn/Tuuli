"""Regression checks for the per-query timing gate."""

import json
import unittest
from unittest.mock import Mock, patch

from check_planning_time import inventory, measure, roster_for


class PlanningTimeTest(unittest.TestCase):
    def test_only_shared_prerequisites_of_the_selected_targets(self):
        cases = {
            "one": {"replacement": {"xforms": ["CXformA"], "dsl_rule_hashes": ["a"]},
                    "rule_subset_check": {"minimal_for_operator": {
                        "Join": [["a", "pre", "b"], ["a", "pre", "c"], ["other"]]}}},
            "two": {"replacement": {"xforms": ["CXformB"], "dsl_rule_hashes": ["b", "c"]}},
        }
        self.assertEqual(roster_for(cases, False), ({"CXformA": "a"}, {"one": ["a"]}))
        self.assertEqual(roster_for(cases, True), ({"CXformA": "a"}, {"one": ["a", "pre"]}))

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
        def check(dsl, optimizer="pg_orca", native_dphyper=False, dsl_dphyper=True,
                  required=(), trace=""):
            bundle = Mock()
            library = b"# syntax: v2\n"
            bundle.read_bytes.return_value = library
            seen = []

            def backend(args, sql, tuples_only=False):
                active = bundle.write_bytes.call_args.args[0]
                if not tuples_only:
                    bundle.write_bytes.assert_called_with(library)
                    self.assertEqual(len(seen), 4)
                    self.assertIn("SET pg_orca.trace_dsl_rule=on;", sql)
                    self.assertIn("SET pg_orca.dsl_only_xforms='CXformCollapseGbAgg';", sql)
                    self.assertIn(f"SET pg_orca.enable_dphyper={'on' if dsl_dphyper else 'off'};", sql)
                    return "Optimizer: pg_orca\n" + trace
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
                                 native_dphyper=native_dphyper, dsl_dphyper=dsl_dphyper,
                                 required=required)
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
        trace = 'DSL_TRACE {"kind":"application","rule_hash":"a","status":"applied"}\n'
        self.assertEqual(check(0.5, required=["a"], trace=trace, dsl_dphyper=False)["status"], "pass")
        row = check(0.5, required=["a", "b"], trace=trace + trace.replace('"a"', '"b"').replace(
            '"applied"', '"constraint_rejected"'))
        self.assertEqual((row["status"], row["missing"], row["dsl_ms"]), ("missing", ["b"], 0.5))
        with self.assertRaisesRegex(ValueError, "disabled xforms fired"):
            check(0.5, required=["a"], trace=trace + "Xform: CXformCollapseGbAgg\n")


if __name__ == "__main__":
    unittest.main()
