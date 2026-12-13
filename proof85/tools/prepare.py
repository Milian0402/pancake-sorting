"""Expand the public data into the Lean project. Unchanged files retain their timestamps.

Python is an encoder. All numbers and all generated proof terms must pass
the independent type checker when the Lean target is built.
"""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import checks
import forest
import pages
import tables

LEAN = pages.INPUT
DATA = (
    "Angledata",
    "Bodydata",
    "Debutnames",
    "Debutplan",
    "Endsdata",
    "Gainnames",
    "Gainplan",
    "Menudata",
    "Ruledata",
    "Savedata",
    "Shifts",
)


def install(source, dest):
    if dest.exists() and dest.read_bytes() == source.read_bytes():
        return
    dest.parent.mkdir(exist_ok=True, parents=True)
    source.replace(dest)


def fingerprint(root):
    digest = sha256()
    for path in sorted(root.rglob("*.lean")):
        name = path.relative_to(root).as_posix()
        digest.update(name.encode("ascii") + b"\0" + sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def generate():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    build = LEAN.parent / ".build"
    build.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=build) as temp:
        out = Path(temp)
        pages.OUT = out
        (out / "Direct").mkdir()
        tables.write()
        pages.gen("tree", "bodydata", 8029869)
        checks.build(LEAN, out)
        forest.graph(LEAN, out, "debut", 3700)
        forest.graph(LEAN, out, "gain", 3100)
        files = list(out.rglob("*.lean"))
        assert {p.stem for p in (out / "Direct").glob("*.lean")} == set(DATA)
        assert len(files) == 1121
        expected = Path(__file__).with_name("generated.sha256").read_text().strip()
        actual = fingerprint(out)
        if expected != actual:
            raise RuntimeError(f"Different generated sources, got {actual}, expected {expected}")
        for path in files:
            install(path, LEAN / path.relative_to(out))
        print(f"Installed {len(files)} reproducible Lean files ({actual}).")


if __name__ == "__main__":
    generate()
