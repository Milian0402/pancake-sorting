#!/usr/bin/env python3
"""Observation-discipline test at a debt-carrying successor.

For each structure (tokens, edges) that has no repaying word, try every free endpoint:
observe it (adversary answers: coincidence with a tracked free endpoint, or a fresh
singleton / forward block / reverse block in any gap), and search every child for a word
with slack >= DEBT. An endpoint "closes" the structure if all of its children pay.
Children that need more are reported so a second observation level can be run on them.
"""
import subprocess, sys, json, os
from multiprocessing import Pool
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from cyclic_cases import (
    Case,
    canonical,
    free_endpoints,
    _expand_at,
    format_tokens,
    format_edges,
    parse_tokens,
    parse_edges,
    token_ids,
)

SEARCHER = os.environ.get("SEARCHER", "./record_case_search")
DEBT = int(os.environ.get("DEBT", "11"))
BFS_CAP = int(os.environ.get("BFS_CAP", "3"))
BF_CAP = int(os.environ.get("BF_CAP", "20"))


def run_search(toks, eds):
    for extra in ([], ["--best-first"]):
        cap = BF_CAP if extra else BFS_CAP
        out = subprocess.run([SEARCHER, toks, eds, str(cap), "10", f"--debt={DEBT}"] + extra,
                             capture_output=True, text=True).stdout.strip().splitlines()
        res = json.loads(out[-1]) if out else {"status": "error"}
        if res["status"] in ("pass", "holds"):
            return res
    return res


def child_task(args):
    sid, endpoint, kind, toks, eds = args
    res = run_search(toks, eds)
    return sid, endpoint, kind, toks, eds, res["status"], res.get("depth"), res.get("slack")


def classify_child(parent: Case, child: Case):
    """Classify an observation answer without relying on canonical endpoint names.

    Canonicalization renames endpoints by their first token occurrence, so neither the
    largest endpoint id nor the last token identifies a run inserted into an earlier gap.
    The number of tracked endpoint values is invariant under renaming: a coincidence adds
    zero, a fresh singleton adds one, and either orientation of a fresh block adds two.
    """
    delta = len(token_ids(child.tokens)) - len(token_ids(parent.tokens))
    if delta == 0:
        return "coincidence"
    if delta == 1:
        return "fresh-singleton"
    if delta == 2:
        return "fresh-block"
    raise ValueError(f"observation child added {delta} endpoint ids")


def main():
    rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
    tasks = []
    meta = {}
    for sid, row in enumerate(rows):
        leaf, toks, eds = row[0], row[1], row[2]
        case = canonical(Case(parse_tokens(toks), parse_edges(eds), False))
        meta[sid] = (leaf, toks, eds)
        for ep in free_endpoints(case):
            try:
                children = _expand_at(case, ep)
            except ValueError as exc:
                print(f"struct {sid} endpoint {ep}: expansion failed: {exc}", file=sys.stderr)
                continue
            for ch in children:
                kind = classify_child(case, ch)
                tasks.append((sid, ep, kind, format_tokens(ch.tokens), format_edges(ch.edges)))
    print(f"{len(rows)} structures, {len(tasks)} children to search", flush=True)
    results = {}
    with Pool(int(os.environ.get("WORKERS", "8"))) as pool:
        for sid, ep, kind, toks, eds, status, depth, slack in pool.imap_unordered(child_task, tasks, chunksize=1):
            results.setdefault((sid, ep), []).append((kind, status, depth, slack, toks, eds))
            print(f"S{sid} ep{ep} {kind} {status} depth={depth} slack={slack}", flush=True)
    print("\n=== summary ===")
    for sid in sorted(meta):
        leaf = meta[sid][0]
        eps = sorted(k[1] for k in results if k[0] == sid)
        best = None
        for ep in eps:
            rs = results[(sid, ep)]
            fails = [r for r in rs if r[1] != "pass"]
            fails_sb = [r for r in fails if r[0] != "fresh-block"]
            line = f"  ep{ep}: {len(rs)} children, {len(fails)} fail ({len(fails_sb)} non-block-fails)"
            if not fails:
                line += "  <== CLOSES"
            elif not fails_sb:
                line += "  <== closes modulo fresh blocks"
            print(f"S{sid} {leaf}{line}")
            if best is None or len(fails) < best[1]:
                best = (ep, len(fails), len(fails_sb))
        print(f"S{sid} {leaf}: best endpoint ep{best[0]} with {best[1]} failing children ({best[2]} non-block)")
    # dump failing children for a second level
    with open(sys.argv[2], "w") as fh:
        for (sid, ep), rs in results.items():
            for kind, status, depth, slack, toks, eds in rs:
                if status != "pass":
                    fh.write(f"{meta[sid][0]}@S{sid}@ep{ep}@{kind}\t{toks}\t{eds}\t{status}\n")


if __name__ == "__main__":
    main()
