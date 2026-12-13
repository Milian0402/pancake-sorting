from __future__ import annotations

from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_record_controller_runtime import verify


def test_constructed_controller_runtime_closes_the_historical_coverage_flags() -> None:
    report = verify(ROOT)
    assert report["status"] == "verified"
    assert report["ordinary_runtime_complete"] is True
    assert report["typed_induction_route_isolated"] is True
    assert report["counts"] == {
        "ordinary_physical_leaves": 2_295,
        "dispatch_routes": 2_427,
        "ordinary_executable_dispatch_routes": 2_426,
        "typed_induction_routes": 1,
        "executable_coverage_edges": 4_397,
        "coverage_dispatch_targets": 94,
        "coverage_macro_targets": 4_271,
        "surplus_root_compounds": 32,
    }
    assert report["constructed_observation_schema"]["historical_generator_required"] is False
    assert report["termination"]["proved"] is True
    assert report["termination"]["observation_edges_strictly_increase_depth"] is True
    assert report["surplus_compounds"]["combined_slack"] == 493
