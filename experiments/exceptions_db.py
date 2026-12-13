"""Small indexed chunks keep the optional fallback's extra memory bounded."""

import json, zipfile, zlib
from pathlib import Path
from functools import lru_cache

HOME = Path(__file__).resolve().parent


def bucket(k):
    return zlib.crc32(k.encode("ascii")) % 64


@lru_cache(maxsize=3)
def part(name, i):
    with zipfile.ZipFile(HOME / "endings.zip") as f:
        return json.loads(f.read(f"{name}/{i}.json"))


def get(name, k):
    return part(name, bucket(k)).get(k)


def verify_all(name, test, need):
    by = [{} for _ in range(64)]
    for k, c in need.items():
        by[bucket(k)][k] = c
    for i, subset in enumerate(by):
        test(part(name, i), subset)
