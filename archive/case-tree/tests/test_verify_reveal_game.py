import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import verify_reveal_game as vg  # noqa: E402
from cyclic_cases import Case, canonical  # noqa: E402


def test_declared_outcomes_reject_canonical_target_collision() -> None:
    case = canonical(Case(((0, 0),), frozenset(), False))
    states = {"honest": case, "alias": case}

    with pytest.raises(AssertionError, match="same canonical outcome"):
        vg.canonical_declared_outcomes(
            "source",
            "observe:0",
            {"honest": (0, 0), "alias": (1_000_000, 0)},
            states,
        )


def test_certificate_rejects_duplicate_state_alias_mutation(tmp_path: Path) -> None:
    """An alias must not mask a forged drop when outcomes are canonicalized."""
    source = ROOT / "data/reveal_certificates/clean_7_9_4_cap4.tsv"
    lines = source.read_text().splitlines()
    header = lines[0].split("\t")
    rows = [dict(zip(header, line.split("\t"))) for line in lines[1:]]
    sinks = {row["state"] for row in rows if row["action"] == "terminal"}
    outcome = next(
        row
        for row in rows
        if row["action"] != "terminal" and row["target"] in sinks
    )
    target = outcome["target"]
    alias = f"{target}_alias"

    honest_drop = outcome["drop"]
    outcome["drop"] = "1000000"
    alias_outcome = outcome.copy()
    alias_outcome["outcome_index"] = "alias"
    alias_outcome["target"] = alias
    alias_outcome["drop"] = honest_drop

    target_rows = [row.copy() for row in rows if row["state"] == target]
    assert target_rows
    for row in target_rows:
        row["state"] = alias
    rows.extend(target_rows)
    rows.append(alias_outcome)

    mutated = tmp_path / "duplicate-state-alias.tsv"
    mutated.write_text(
        "\n".join(
            ["\t".join(header)]
            + ["\t".join(row[column] for column in header) for row in rows]
        )
        + "\n"
    )

    with pytest.raises(AssertionError, match="same canonical case"):
        vg.verify(
            mutated,
            singleton=7,
            block=9,
            flip_cost=4,
            scale=64,
            credit_cap=10_000_000,
            clean=True,
        )
