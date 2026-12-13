from __future__ import annotations

import json
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_record_source_replacements import verify


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"


def run_verify(
    *,
    fixed: Path = DATA / "record_source_fixed_paths.tsv",
    first_manifest: Path = DATA / "record_source_observation_manifest.json",
):
    return verify(
        DATA / "published_18_11_certificate.txt.gz",
        DATA / "record_source_roots.tsv",
        fixed,
        first_manifest,
        DATA / "record_source_observation_cases.tsv",
        DATA / "record_source_observation_paths.tsv",
        DATA / "record_source_second_observation_manifest.json",
        DATA / "record_source_second_observation_cases.tsv",
        DATA / "record_source_second_observation_paths.tsv",
    )


def test_306_source_cases_close_with_only_positive_witnesses() -> None:
    report = run_verify()
    assert report["closed_source_leaves"] == 306
    assert report["open_source_leaves"] == ["8-8c-a", "8-8c-n"]
    assert report["methods"] == {
        "fixed": 254,
        "one_observation": 46,
        "structurally_impossible": 4,
        "two_observations": 2,
    }
    assert report["minimum_component_contractions"] >= 1
    assert report["minimum_path_slack"] >= 0
    assert report["negative_search_results_used"] is False
    assert report["record_theorem_proved"] is False


def test_corrupt_positive_path_fails_closed(tmp_path: Path) -> None:
    source = DATA / "record_source_fixed_paths.tsv"
    rows = source.read_text(encoding="utf-8").splitlines()
    fields = rows[1].split("\t")
    assert fields[1] == "pass"
    fields[3] = "999"
    rows[1] = "\t".join(fields)
    corrupt = tmp_path / "fixed.tsv"
    corrupt.write_text("\n".join(rows) + "\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="malformed positive path"):
        run_verify(fixed=corrupt)


def test_missing_observation_outcome_fails_closed(tmp_path: Path) -> None:
    source = DATA / "record_source_observation_manifest.json"
    manifest = json.loads(source.read_text(encoding="utf-8"))
    assert manifest[0]["endpoints"][0]["children"]
    manifest[0]["endpoints"][0]["children"].pop()
    corrupt = tmp_path / "manifest.json"
    corrupt.write_text(json.dumps(manifest), encoding="utf-8")
    with pytest.raises(AssertionError, match="child numbering is incomplete"):
        run_verify(first_manifest=corrupt)
