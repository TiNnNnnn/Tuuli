"""Regression checks for the per-query timing gate."""

import json
import unittest
from unittest.mock import patch

from check_planning_time import measure


class PlanningTimeTest(unittest.TestCase):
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
