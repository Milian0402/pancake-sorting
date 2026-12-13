"""Generate independent kernel checks and combine at their common ancestors."""


def partition(root, records, budget):
    # A leaf costs one unit, an internal decision costs two more.
    done = set()
    work = {}
    jobs = []

    def size(pc, path):
        if path in done:
            return 0
        if pc not in records:
            return 1
        work[path] = 2 + sum(size(child, path + (j,)) for j, child in enumerate(records[pc]))
        return work[path]

    def split(pc, path):
        if path in done or pc not in records:
            return
        if work[path] <= budget:
            done.add(path)
            jobs.append((work[path], path))
        else:
            for j, child in enumerate(records[pc]):
                split(child, path + (j,))

    while True:
        work.clear()
        jobs.clear()
        if size(root, ()) <= budget:
            return
        split(root, ())
        assert jobs
        # First-fit decreasing with ordered ties for deterministic source.
        bins = []
        for n, path in sorted(jobs, reverse=True):
            for entry in bins:
                if entry[0] + n <= budget:
                    entry[0] += n
                    entry[1].append(path)
                    break
            else:
                bins.append([n, [path]])
        yield bins


def forest(source_dir, build, cap, namespace, name, root, records, budget, lanes=2):
    folder = build / "Direct" / "Checks"
    folder.mkdir(exist_ok=True, parents=True)
    source = "Direct." + cap + "Design"
    head = f"""open {namespace}
set_option maxHeartbeats 0
set_option maxRecDepth 8192
"""
    seq = 0
    for level, group in enumerate(partition(root, records, budget)):
        print(
            name,
            "phase",
            level,
            len(group),
            "batches",
            sum(len(g) for n, g in group),
            "roots",
            max(len(g) for n, g in group),
            "maximum roots per batch",
        )
        # Independent subtrees only need the preceding phase. Group them
        # into short import chains to bound concurrency and let two parts
        # of the large opening proof build in parallel. Every chain end
        # must be imported before the next phase can use these proofs.
        ends = []
        names = []
        for _, paths in group:
            if len(names) == 90 * lanes:
                ends.extend(names[-lanes:])
                names = []
            label = f"{cap}Tree{seq:04d}"
            parent = names[-lanes] if len(names) >= lanes else source
            seq += 1
            directions = ",\n   ".join(str(list(path)) for path in paths)
            body = f"""import {parent}
{head}run_elab forest {name}Design [{directions}]
"""
            (folder / (label + ".lean")).write_text(body)
            names.append("Direct.Checks." + label)
        ends.extend(names[-lanes:])
        imports = "".join(f"import {parent}\n" for parent in ends)
        label = f"{cap}Part{level}"
        assert (source_dir / (label + ".lean")).read_text() == imports
        source = "Direct." + label


def graph(source, build, name, budget):
    import pages

    data = (source / (name + ".txt")).read_bytes()
    i = 0

    def number(n=1):
        nonlocal i
        x = sum((data[i + k] - 33) * 94**k for k in range(n))
        i += n
        return x

    count, entry, _ = number(3), number(5), number()
    keys = [number(8) for j in range(count)]
    assert keys[0] == 1
    base = i
    stream = bytearray()
    addresses = {}
    records = {}
    while i < len(data):
        pos = i - base
        tag = number()
        if tag == 0:
            length = number()
            if length == 93:
                word = [number(2) for _ in range(number(2))]
            else:
                word = [number() for _ in range(length)]
            blob = bytes((0, len(word), *word))
        else:
            assert tag in (1, 2)
            j = number(2)
            assert j < count
            cut = bytes([number()]) if tag == 2 else b""
            refs = [addresses[number(5)] for _ in range(number(2))]
            blob = bytes((tag, len(refs))) + j.to_bytes(2, "little") + cut
            blob += b"".join(k.to_bytes(4, "little") for k in refs)
        assert len(blob) <= 1024
        if len(stream) % 1024 + len(blob) > 1024:
            stream += bytes(-len(stream) % 1024)
        addresses[pos] = len(stream)
        if tag:
            records[len(stream)] = refs
        stream += blob
    assert i == len(data)
    blocks = {
        i // 1024: int.from_bytes(stream[i : i + 1024], "little")
        for i in range(0, len(stream), 1024)
    }
    pages.store(
        dict(enumerate(keys)),
        name + "names",
        pre="import Pancakes.Packed\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0",
    )
    pages.store(blocks, name + "plan")
    opening = name == "debut"

    ns = "Pancakes.Direct.Local" + ("" if opening else ".Guards")

    cap = name.capitalize()
    design = (source / "Direct" / (cap + "Design.lean")).read_text()
    assert f"def {name}Root := {addresses[entry]}\n" in design
    assert f"def {name}Net : Net := ⟨{count}," in design
    forest(
        source / "Direct",
        build,
        cap,
        ns,
        name,
        addresses[entry],
        records,
        budget,
        4 if opening else 2,
    )
    print(name, count, "paths", len(addresses), "records", len(stream), "bytes")
