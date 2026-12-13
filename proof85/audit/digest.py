"""Confirm the exact inputs used for the published replay counts."""

from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def digest():
    files = [*ROOT.glob("lean/*.txt"), ROOT / "history/history.jsonl", ROOT / "history/closure.csv"]
    for pattern in ("Hub*.lean", "Panel*.lean", "Pack[0-9]*.lean", "Cells.lean", "Twelve.lean"):
        files.extend((ROOT / "lean" / "Direct").glob(pattern))
    return "".join(
        f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
        for p in sorted(files)
    )


if __name__ == "__main__":
    manifest = (ROOT / "audit/inputs.sha256").read_text()
    if digest() != manifest:
        raise SystemExit("Data differs from audit/inputs.sha256")
    print(f"Matched {len(manifest.splitlines())} certificate and history digests.")
