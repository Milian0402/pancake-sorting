"""Install or check the external 18/11 cases and reconstruct historical inputs."""

import argparse
import gzip
import hashlib
import http.client
import io
import os
from pathlib import Path
import sys
import tempfile
import urllib.request
import zlib

ARCHIVE = Path(__file__).resolve().parents[1] / "archive" / "case-tree"
DATA = ARCHIVE / "data"
MANIFEST = Path(__file__).with_name("2009.sha256")
SOURCE = "published_18_11_certificate.txt.gz"
URL = (
    "https://web.archive.org/web/20130311045101id_/http://www.utdallas.edu:80/"
    "~hal/PancakeSolution/pm/Completed%20Solution%209-5-07.txt"
)

sys.path.insert(0, str(ARCHIVE / "src"))
import verify_published_certificate as cert
from translate_champion import format_edges, format_tokens, parse_state_objects, translate_state
from verify_record_source_replacements import archive_source_case, near_record_score


def read_source(stream, *, require_gzip=False):
    """Bound the transfer and the expanded file, then verify the exact original bytes."""
    size = cert.EXPECTED_SIZE
    limit = size * 2  # Allow a gzip container with no compression.
    raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("input exceeds the transfer limit")
    if raw.startswith(b"\x1f\x8b"):
        with gzip.GzipFile(fileobj=io.BytesIO(raw)) as zipped:
            raw = zipped.read(size + 1)
    elif require_gzip:
        raise ValueError(f"{SOURCE} must be gzip. Move it aside and use --file PATH to import it.")
    if len(raw) != size or hashlib.sha256(raw).hexdigest() != cert.EXPECTED_SHA256:
        raise ValueError("wrong size or SHA-256 for the 2009 source, check for HTML or modified text")
    return raw


def local_source(path):
    if not path.is_file():
        raise ValueError(
            f"{path.name} is missing. From the repository root run 'make fetch-2009' "
            "or 'python3 scripts/cases_2009.py --file PATH'."
        )
    with path.open("rb") as stream:
        return read_source(stream, require_gzip=path == DATA / SOURCE)


def download():
    # The pinned snapshot serves the raw file directly. Refuse redirects to other URLs.
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, *args, **kwargs):
            return None

    opener = urllib.request.build_opener(NoRedirect)
    try:
        with opener.open(URL, timeout=45) as response:
            if response.status != 200:
                raise ValueError(f"unexpected HTTP status {response.status}")
            return read_source(response)
    except (OSError, EOFError, http.client.HTTPException, ValueError, zlib.error) as error:
        raise ValueError(f"archive download failed ({error}). Try --file PATH with a saved copy.") from error


def seed_rows(entries):
    rows = ["state\ttokens\tedges\tmarker\tcredit\taction\toutcome_index\ttarget\tdrop\tcost\ttag\n"]
    for name, (tokens, edges) in entries:
        rows.append(f"{name}\t{tokens}\t{edges}\t\t0\tterminal\t0\t-\t0\t0\t-\n")
    return "".join(rows).encode("ascii")


def reconstruct(raw):
    """Recreate the historical inputs omitted from the source distribution."""
    cases = cert.parse_certificate(raw.decode("ascii"))
    starts = {case.name: case.states[0] for case in cases}
    files = {}

    # Each archived search log lists the exact IDs of its input batch in order.
    batches = {
        "failing_252.tsv": [f"wave1_{i}.tsv" for i in range(8)],
        "survivors_192.tsv": [f"wave2_{i}.tsv" for i in range(8)],
        **{f"final_wave_d{d}.tsv": [f"final_wave_out_{d}.tsv"] for d in (14, 15, 16)},
    }
    for name, logs in batches.items():
        ids = [row.split("\t")[0] for log in logs for row in (DATA / log).read_text().splitlines()]
        files[name] = "".join(f"{key}\t{starts[key]}\n" for key in ids).encode("ascii")

    # The older reveal-game translator omits cells it cannot canonicalize.
    # The later record audit retains those cells, including impossible roots.
    by_id = {}
    tight = {}
    roots = ["id\tmeta\ttokens\tedges\n"]
    for case in cases:
        state = case.states[0]
        seed = translate_state(parse_state_objects(state))
        if seed is not None:
            pair = (format_tokens(seed.tokens), format_edges(seed.edges))
            by_id[case.name] = pair
            if case.score_numerator == 0:
                tight.setdefault(pair, case.name)
        if case.name != cert.EXPECTED_STAR_CASE and near_record_score(case) > 0:
            root = archive_source_case(state)
            roots.append(f"{case.name}\t\t{format_tokens(root.tokens)}\t{format_edges(root.edges)}\n")
    files["record_source_roots.tsv"] = "".join(roots).encode("ascii")
    seeds = dict.fromkeys(by_id.values())
    files["champion_seeds.tsv"] = seed_rows((f"seed{i}", pair) for i, pair in enumerate(seeds))
    files["champion_tight_seeds.tsv"] = seed_rows((f"tight_{key}", pair) for pair, key in tight.items())
    for name in ("easy_validation", "motif_a"):
        ids = (DATA / f"{name}.ids").read_text().splitlines()
        files[f"{name}_cases.tsv"] = seed_rows((key, by_id[key]) for key in ids)

    # The combined campaign started with a separate pool of 31,886 states.
    base = (DATA / "assault_base.tsv").read_text().splitlines()[1:]
    pool = dict.fromkeys(tuple(row.split("\t")[1:3]) for row in base)
    pool.update(seeds)
    files["assault_seeds.tsv"] = seed_rows((f"as{i}", pair) for i, pair in enumerate(pool))
    # Two research records contain our results alongside source positions.
    # Their .in files preserve the records with {case-ID} references instead.
    for name in ("near_record_p2_probe.tsv", "night1/ready_signature.txt"):
        template = (DATA / (name + ".in")).read_text(encoding="utf-8")
        files[name] = template.format_map(starts).encode("utf-8")
    return files


def check_tables(files):
    actual = {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
    expected = {name: digest for digest, name in (line.split() for line in MANIFEST.read_text().splitlines())}
    errors = sorted(name for name in actual.keys() | expected.keys() if actual.get(name) != expected.get(name))
    if errors:
        raise ValueError(f"historical SHA-256 mismatch for {', '.join(errors)}")


def install(files, check_only):
    # Check the whole batch before writing. Never replace an existing path.
    pending = []
    for name, data in files.items():
        path = DATA / name
        if path.is_symlink() or path.parent.is_symlink():
            raise ValueError(f"refusing symbolic link {name}")
        if path.exists():
            if name == SOURCE:
                local_source(path)  # Equivalent gzip encodings are fine.
            elif path.read_bytes() != data:
                raise ValueError(f"{name} differs from the pinned input. Move it aside before retrying.")
        elif check_only:
            raise ValueError(f"{name} is missing. Run 'make fetch-2009' from the repository root.")
        else:
            pending.append((path, data))
    for path, data in pending:
        with tempfile.NamedTemporaryFile(dir=DATA, prefix=".cases-2009-") as tmp:
            tmp.write(data)
            tmp.flush()
            os.link(tmp.name, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--download", action="store_true", help="use the pinned HTTPS snapshot if missing")
    mode.add_argument("--file", type=Path, help="use a saved raw text or gzip file offline")
    mode.add_argument("--check", action="store_true", help="verify all installed files offline")
    mode.add_argument("--show", metavar="ID", help="print a named case from the installed file")
    args = parser.parse_args()
    target = DATA / SOURCE
    try:
        if target.is_symlink():
            raise ValueError(f"refusing symbolic link {SOURCE}")
        if args.file is not None:
            raw = local_source(args.file)
        elif args.download and not target.exists():
            raw = download()
        else:
            raw = local_source(target)
        if args.show is not None:
            for block in raw.decode("ascii").strip().split("\n\n"):
                if block.splitlines()[0] == f"({args.show})":
                    print(block)
                    return
            raise ValueError(f"unknown case {args.show!r}")
        tables = reconstruct(raw)
        check_tables(tables)
        install({SOURCE: gzip.compress(raw, compresslevel=9, mtime=0), **tables}, args.check)
        print(f"Verified the 2009 source ({len(raw):,} bytes) and {len(tables)} historical files.")
    except (OSError, EOFError, KeyError, ValueError, zlib.error) as error:
        parser.exit(1, f"2009 cases: {error}\n")


if __name__ == "__main__":
    main()
