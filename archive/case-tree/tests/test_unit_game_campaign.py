from __future__ import annotations

import json
import random
import shutil
import subprocess
from pathlib import Path

import pytest

from attach_strategy import choose2, choose3, choose_look
from attach_strategy import play as attach_play
from probe_unit_game import phi_play

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def binary(tmp_path_factory):
    compiler = shutil.which("cc")
    if compiler is None:
        pytest.skip("a C compiler is required for the campaign tool")
    out = tmp_path_factory.mktemp("campaign") / "unit_game_campaign"
    subprocess.run([compiler, "-O2", "-std=c11", str(ROOT / "src" / "unit_game_campaign.c"),
                    "-o", str(out), "-lm"], check=True)
    return out


def python_lines(P):
    d, c, _ = attach_play(P)
    lines = [f"attach {d} " + " ".join(map(str, c))]
    for name, disciplined in (("phi", False), ("disc", True)):
        d, c = phi_play(P, disciplined)
        lines.append(f"{name} {d} " + " ".join(map(str, c)))
    for name, chooser in (("attach2", choose2), ("attach3", choose3), ("look", choose_look)):
        d, c, _ = attach_play(P, chooser=chooser)
        lines.append(f"{name} {d} " + " ".join(map(str, c)))
    return [line.strip() for line in lines]


def test_c_players_match_python_move_for_move(binary):
    rng = random.Random(77)
    stacks = [rng.sample(range(n), n) for n in rng.choices(range(6, 31, 2), k=25)]
    stacks.append(json.loads((ROOT / "data" / "unit_game" / "attach_instances.json").read_text())
                  ['instances'][2]['stack'])
    inp = "\n".join(" ".join(map(str, P)) for P in stacks) + "\n"
    out = subprocess.run([str(binary), "validate"], input=inp, capture_output=True, text=True,
                         check=True).stdout.strip().splitlines()
    expected = [line for P in stacks for line in python_lines(P)]
    assert [line.strip() for line in out] == expected


def test_c_beam_matches_python(binary):
    from probe_unit_game import beam_play
    rng = random.Random(78)
    stacks = [rng.sample(range(n), n) for n in (8, 12, 14, 16, 20)]
    inp = "\n".join(" ".join(map(str, P)) for P in stacks) + "\n"
    out = subprocess.run([str(binary), "validate-beam", "30"], input=inp, capture_output=True,
                         text=True, check=True).stdout.strip().splitlines()
    for P, line in zip(stacks, out):
        d, c = beam_play(P, 30)
        assert line.split() == ["beam", str(d)] + [str(x) for x in c]
