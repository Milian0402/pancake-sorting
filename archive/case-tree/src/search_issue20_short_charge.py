#!/usr/bin/env python3
"""Find a post-opening setup-plus-join counterexample to the unguarded charge."""
from __future__ import annotations

import argparse
import importlib.util
import itertools
import json
import sys
from dataclasses import asdict
from pathlib import Path
from types import ModuleType


def load_local() -> ModuleType:
    path = Path(__file__).with_name("issue20_local_audit.py")
    spec = importlib.util.spec_from_file_location("issue20_local_audit", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def find_witness(
    max_n: int = 8,
    required_raw: int | None = 15,
    required_kappa: int | None = 14,
) -> dict[str, object] | None:
    local = load_local()
    for n in range(4, max_n + 1):
        for start in itertools.permutations(range(n)):
            start_features = local.features(start)
            if start_features.no_block:
                continue
            start_potential = local.potential_original(start)
            for first_cut in range(2, n):
                if local.flip_kind(start, first_cut) != "restart":
                    continue
                middle = local.flip(start, first_cut)
                middle_features = local.features(middle)
                first_drop = start_potential - local.potential_original(middle)
                if first_drop != 0 or middle_features.no_block:
                    continue
                for second_cut in range(2, n + 1):
                    if local.flip_kind(middle, second_cut) != "productive":
                        continue
                    end = local.flip(middle, second_cut)
                    end_features = local.features(end)
                    if end_features.no_block:
                        continue
                    raw = local.raw_drop(middle_features, end_features)
                    kappa = local.correction_drop(middle_features, end_features)
                    if required_raw is not None and raw != required_raw:
                        continue
                    if required_kappa is not None and kappa != required_kappa:
                        continue
                    second_drop = local.potential_original(middle) - local.potential_original(end)
                    surplus = first_drop + second_drop - 28
                    if surplus < 0:
                        continue
                    return {
                        "n": n,
                        "start": start,
                        "middle": middle,
                        "end": end,
                        "flips": (first_cut, second_cut),
                        "drops": (first_drop, second_drop),
                        "raw_drop": raw,
                        "correction_drop": kappa,
                        "surplus": surplus,
                        "start_features": asdict(start_features),
                        "middle_features": asdict(middle_features),
                        "end_features": asdict(end_features),
                    }
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--raw", type=int, default=15)
    parser.add_argument("--kappa", type=int, default=14)
    parser.add_argument(
        "--out", type=Path, default=Path("data/issue20_short_charge_witness.json")
    )
    args = parser.parse_args()

    witness = find_witness(args.max_n, args.raw, args.kappa)
    if witness is None:
        raise SystemExit("no witness found")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(witness, indent=2, sort_keys=True)
    args.out.write_text(text + "\n", encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
