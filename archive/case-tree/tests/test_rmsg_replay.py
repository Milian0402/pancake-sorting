"""The retained-material successor game replays every archived macro exactly, and the
two recurrences it found are reproducible in seconds."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import rmsg  # noqa: E402

CERT = Path(__file__).resolve().parents[1] / "data" / "published_18_11_certificate.txt.gz"


def _leaves():
    leaves = rmsg.load_leaves(CERT)
    assert len(leaves) == 2295
    assert rmsg.selftest_quiet(leaves)
    return leaves


def test_replay_reproduces_every_archived_macro():
    leaves = _leaves()
    vectors = {}
    for leaf in leaves:
        vectors[leaf.vector] = vectors.get(leaf.vector, 0) + 1
    assert vectors[(1, -5, 6)] == 250
    assert vectors[(-2, -1, 6)] == 302
    assert sum(1 for leaf in leaves if leaf.slack == 0) == 250
    assert sum(1 for leaf in leaves if leaf.slack < 0) == 308
    assert min(leaf.slack for leaf in leaves if leaf.slack > 0) == 92


def _closes(leaves, start, cycle):
    by = {leaf.name: leaf for leaf in leaves}
    units, edges, nid = rmsg.initial_state_for(by[start])
    key0 = rmsg.state_key(units, edges)
    states = [(units, edges, nid)]
    for step, name in enumerate(cycle):
        leaf = by[name]
        nxt = {}
        for su, se, snid in states:
            for final, fedges, _lid, n2 in rmsg.Embedder(leaf, su, se, snid).run():
                k = rmsg.state_key(final, fedges)
                if step == len(cycle) - 1 and k == key0:
                    return True
                nxt.setdefault(k, n2)
        states = [(k[0], k[1], n2) for k, n2 in nxt.items()]
    return False


def test_hard_leaf_8_8c_n_recurs_through_two_p1_leaves():
    leaves = _leaves()
    assert _closes(leaves, "8-8c-n", ["3-1a-h", "9-1a-d", "8-8c-n"])


def test_hard_leaf_8_8c_a_admits_no_zero_or_negative_continuation():
    leaves = _leaves()
    by = {leaf.name: leaf for leaf in leaves}
    units, edges, nid = rmsg.initial_state_for(by["8-8c-a"])
    for leaf in leaves:
        if leaf.slack > 0:
            continue
        assert not rmsg.Embedder(leaf, units, edges, nid).run(limit=1), leaf.name
    assert rmsg.Embedder(by["1"], units, edges, nid).run(limit=1)
