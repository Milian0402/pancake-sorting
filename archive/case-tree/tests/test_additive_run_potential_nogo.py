from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_additive_run_potential_nogo import verify


CERTIFICATE = Path("data/published_18_11_certificate.txt.gz")


def test_exact_archive_leaves_force_additive_potential_contradiction() -> None:
    report = verify(CERTIFICATE)
    assert report["verdict"] == "infeasible"
    assert report["p1_leaf"] == "3-1a-c-h"
    assert report["p1_merge_groups"] == ["BS", "BSS", "SS"]
    assert report["hard_leaves"] == ["8-8c-a", "8-8c-n"]
    assert report["forced_w2_upper"] == 2395
    assert report["forced_w2_lower"] == "4801/2"
    assert report["infeasible_gap"] == "11/2"
    assert report["candidate_11A"] == 19789
    assert report["required_18C"] == 19800
    assert report["excluded_shortcut"]
    assert report["history_dependent_controller_still_open"]
