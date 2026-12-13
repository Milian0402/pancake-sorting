"""Check the self-contained Lean studies from August and September."""

import os
from pathlib import Path
import subprocess
import tempfile


ARCHIVE = Path(__file__).resolve().parents[1] / "archive"


def main() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        Path(tmp, "proof").mkdir()
        count = 0
        for collection in ("case-tree", "variants"):
            root = ARCHIVE / collection
            # AnchoredRuntimeProjection imports AnchoredPortCycle.
            for path in sorted((root / "proof").glob("*.lean")):
                rel = path.relative_to(root)
                print(f"Checking {collection}/{rel}", flush=True)
                cmd = ["lean", str(rel)]
                if path.stem == "AnchoredPortCycle":
                    cmd.extend(["-o", str(Path(tmp, rel.with_suffix(".olean")))])
                subprocess.run(cmd, check=True, cwd=root, env=env)
                count += 1
        print(f"Checked {count} historical modules.")


if __name__ == "__main__":
    main()
