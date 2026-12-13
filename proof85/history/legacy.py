"""Write optional, kernel-only historical checks under a proof project."""

from argparse import ArgumentParser
from pathlib import Path
from shutil import copyfile

from history import audit


def encode(tiles, edges, commands):
    data = [len(tiles), len(edges), len(commands)]
    for t in tiles:
        data.extend([t[0] + 1, t[1] + 1] if t else [0, 0])
    for edge in edges:
        data.extend(edge)
    data.extend(commands)
    return hex(int.from_bytes(bytes(data), "little"))


def write(target):
    folder = target / "Direct" / "History"
    folder.mkdir(exist_ok=True)
    copyfile(Path(__file__).with_name("Review.lean"), folder / "Review.lean")
    rows = [encode(*args) for args in audit()]
    labels = []
    batch = 72
    for i, j in enumerate(range(0, len(rows), batch)):
        name = f"rows{i:02d}"
        prev = "Review" if not i else labels[-1]
        parts = rows[j : j + batch]
        listing = ",\n   ".join(parts)
        lean = f"""import Direct.History.{prev}

namespace Pancakes.History
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def {name} : List Nat :=
  [{listing}]

theorem {name}Ok : {name}.all accepts := by decide +kernel
theorem {name}Size : {name}.length = {len(parts)} := by decide +kernel
end Pancakes.History
"""
        (folder / (name + ".lean")).write_text(lean)
        labels.append(name)
    all_rows = " ++\n  ".join(labels)
    passed = ",\n    ".join(x + "Ok" for x in labels)
    counts = ",\n    ".join(x + "Size" for x in labels)
    result = f"""import Direct.History.{labels[-1]}

namespace Pancakes.History
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def archive : List Nat :=
  {all_rows}

theorem size : archive.length = {len(rows)} := by
  simp only [archive, List.length_append, {counts}]
  <;> decide

theorem passed : archive.all accepts := by
  simp only [archive,List.all_append, {passed}]
  <;> decide

theorem approved (r : Nat) (m : r ∈ archive) : Wins (decode r) :=
  List.all_eq_true.mp passed r m

#print axioms approved
#print axioms progress
end Pancakes.History
"""
    (target / "Direct" / "History.lean").write_text(result)
    print(f"Wrote {len(rows)} finite checks in {len(labels)} batches")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    write(parser.parse_args().project)
