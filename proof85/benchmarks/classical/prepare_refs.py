"""Build the historical controls from the bundled solver and an external input."""

import os
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILD = HERE / ".build"
ARCHIVE = HERE.parents[2] / "archive"
BASE = ARCHIVE / "baseline" / "solver"
CERTIFICATE = ARCHIVE / "case-tree/data/published_18_11_certificate.txt.gz"
SOURCES = (
    "beam.hpp",
    "book.hpp",
    "checkpoint.hpp",
    "cyclic.hpp",
    "dozen.hpp",
    "finish.hpp",
    "limits.hpp",
    "make_tables.cpp",
    "pancakes.cpp",
    "pancakes.h",
    "pattern.hpp",
    "previous.hpp",
    "rope.hpp",
    "scale.cpp",
    "traverse.hpp",
)
SOURCE_HASH = "f0d7a279d76b09edd176e3c8adcb5f489672b3d84972c237872f78f8796cb52e"
TABLE_HASH = "8dfb9f1bf45415deb34b8bb4279f670c4ed68a31a295738842f72ec4b6e3515e"
EXTRA_HASH = "5c508bad17bfc5f343a84543f7190aad01a50362b6feb2f710d091ab042adb6a"


def baseline():
    source = os.environ.get("BASE_SOLVER", BASE)
    files = {}
    digest = sha256()
    for name in SOURCES:
        data = (Path(source) / name).read_bytes()
        files[name] = data
        digest.update(name.encode() + b"\0")
        digest.update(sha256(data).digest())
    if digest.hexdigest() != SOURCE_HASH:
        raise ValueError(f"Unexpected baseline sources. Check the original files in {BASE}.")
    old = BUILD / "old"
    (old / ".build").mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        (old / name).write_bytes(data)


def case_table():
    if os.environ.get("CASES_INC"):
        return Path(os.environ["CASES_INC"]).read_bytes()
    source = os.environ.get("PUBLISHED_CASES", CERTIFICATE)
    if not Path(source).is_file():
        raise SystemExit(
            "Missing 2009 case table. Run 'make fetch-2009' from the repository root "
            "or see archive/case-tree/PUBLISHED_18_11.md for offline setup."
        )
    return subprocess.check_output([sys.executable, HERE / "make_cases.py", source])


def install(name, data, expected):
    digest = sha256(data).hexdigest()
    if digest != expected:
        raise ValueError(f"Unexpected {name} digest {digest}")
    (BUILD / name).write_bytes(data)


if __name__ == "__main__":
    table = case_table()
    baseline()
    install("cases.inc", table, TABLE_HASH)
    extra = subprocess.check_output([sys.executable, HERE / "make_refinements.py"])
    install("refinements.inc", extra, EXTRA_HASH)
