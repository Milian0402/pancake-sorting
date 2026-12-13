import ast
from collections import defaultdict
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from search_compound_transitions import (  # noqa: E402
    CaseRow,
    canonical_serialization,
    search_source,
    static_case,
)


def test_candidate_search_does_not_import_replay_verifiers():
    tree = ast.parse((ROOT / "src" / "search_compound_transitions.py").read_text())
    imports = {
        alias.name
        for node in ast.walk(tree)
        if isinstance(node, ast.Import)
        for alias in node.names
    }
    imports.update(
        node.module or ""
        for node in ast.walk(tree)
        if isinstance(node, ast.ImportFrom)
    )
    assert not any(module.startswith("verify_") for module in imports)


def test_search_keeps_distinct_exact_states_with_the_same_case_type():
    source = CaseRow(
        "source",
        ((0, 0), None, (1, 1), None),
        frozenset({(0, 1)}),
    )
    targets = defaultdict(list)
    targets[canonical_serialization(static_case(source))].append(source.case_id)

    found, state_count = search_source(
        source,
        targets,
        min_depth=1,
        max_depth=3,
    )

    assert state_count == 32
    assert found == [
        ("source", (3,)),
        ("source", (4, 1, 4)),
        ("source", (4, 3, 4)),
    ]
