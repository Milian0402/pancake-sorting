from __future__ import annotations

import json

from alternating_graph import SUMMARY, check_rules, exact_table


def test_rules_and_small_exact_tables_match_the_summary():
    stored = json.loads(SUMMARY.read_text())
    rules = check_rules()
    assert rules == stored['rules']
    assert not any('violations' in k for k in rules)
    assert [exact_table(r) for r in range(3, 7)] == stored['exact']
    assert [row['diameter'] for row in stored['exact']] == [3, 5, 7, 9]
