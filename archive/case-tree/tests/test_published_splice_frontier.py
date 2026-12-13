from __future__ import annotations

import importlib.util
import sys
from functools import lru_cache
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))


def load_module(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


@lru_cache(maxsize=1)
def frontier() -> tuple[ModuleType, dict, tuple]:
    compiler = load_module(
        "published_controller_for_splice_test",
        SRC / "compile_published_controller.py",
    )
    extractor = load_module(
        "published_splice_frontier_test",
        SRC / "extract_published_splice_frontier.py",
    )
    bundle = compiler.compile_controller(
        ROOT / "data/published_18_11_certificate.txt.gz"
    )
    rows = extractor.extract_splices(bundle)
    return extractor, bundle, rows


def test_binding_frontier_census_and_cycle() -> None:
    extractor, bundle, rows = frontier()
    report = extractor.summarize(bundle, rows)

    assert report["status"] == "complete tight 18/11 splice frontier extracted"
    assert report["binding_cycle"] == {
        "composition": "2*P1 + P2",
        "delta_blocks": 0,
        "delta_singletons": -11,
        "flips": 18,
        "score_numerator": 0,
        "strict_improvement_requirement": (
            "a repeatable replacement must make the cycle score <= -1"
        ),
    }
    assert report["families"]["P1"]["leaf_count"] == 250
    assert report["families"]["P1"]["transition_count"] == 1500
    assert report["families"]["P2"]["leaf_count"] > 0
    assert report["families"]["P2"]["transition_count"] == (
        6 * report["families"]["P2"]["leaf_count"]
    )
    assert report["families"]["P1+P2"]["leaf_count"] == 5
    assert report["families"]["P1+P2"]["transition_count"] == 60
    assert report["families"]["2P2"]["leaf_count"] == 1
    assert report["families"]["2P2"]["transition_count"] == 12
    assert report["tight_leaf_count"] == 558
    assert report["total_rows"] == 3384
    assert report["total_rows"] == sum(
        family["transition_count"] for family in report["families"].values()
    )
    assert all(report["leaf_score_check"].values())
    assert report["boundary_semantics"] == {
        "exact_symbolic_states_embedded": True,
        "verified_internal_continuations": 2826,
        "unresolved_outer_dispatch_exits": 558,
        "successor_controller_ids_embedded": False,
    }


def test_every_splice_telescopes_to_its_binding_vector() -> None:
    extractor, _, rows = frontier()
    for row in rows:
        expected = extractor.FAMILIES[row.family]
        assert row.prefix_delta_blocks + row.suffix_delta_blocks == expected[0]
        assert (
            row.prefix_delta_singletons + row.suffix_delta_singletons
            == expected[1]
        )
        assert row.prefix_flips + row.suffix_flips == expected[2]
        assert row.prefix_score_numerator + row.suffix_score_numerator == 0
        assert row.prefix_debt_numerator == max(
            0, row.prefix_score_numerator
        )
        assert row.suffix_debt_numerator == max(
            0, row.suffix_score_numerator
        )
        assert (
            row.replacement_suffix_strict_target
            == row.suffix_score_numerator - 1
        )
        assert (
            row.replacement_prefix_strict_target
            == row.prefix_score_numerator - 1
        )
        assert row.source_state
        assert row.target_state
        if row.continuation_kind == "verified_leaf_suffix":
            assert row.continuation_transition_id is not None
        else:
            assert row.continuation_kind == "unresolved_outer_dispatch"
            assert row.continuation_transition_id is None
        assert row.successor_controller_id is None


def test_tsv_output_is_deterministic(tmp_path: Path) -> None:
    extractor, _, rows = frontier()
    output = tmp_path / "splices.tsv"
    extractor.write_tsv(rows, output)
    lines = output.read_text(encoding="utf-8").splitlines()
    assert len(lines) == len(rows) + 1
    assert lines[0].startswith("family\tleaf_id\tleaf_name\tstep\ttransition_id")
    assert "\r" not in output.read_text(encoding="utf-8")
