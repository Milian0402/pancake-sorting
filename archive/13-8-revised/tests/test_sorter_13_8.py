"""Unit tests for Gate 3 (standalone executable 13/8 pancake sorter)."""
from __future__ import annotations

import itertools
import json
import random
import unittest

from audit_13_8_certificate import C, CERT_PATH, FINISH_CERT_PATH, norm_edge
from pancake_13_8_sorter import (
    StandaloneSorter,
    bound_for_n,
    execute_piece_word,
    execute_symbolic_cuts,
    make_adversarial_perms,
    maximal_runs,
    phi_of,
    realize_symbolic_state,
    verify_all_180_prestates,
)


def _realize_spanning_cycle(tokens: tuple, edges: frozenset, blk_len: int = 2) -> list[int]:
    adj: dict[int, list[int]] = {}
    ep_to_run: dict[int, int] = {}
    for idx, (l, r) in enumerate(tokens):
        adj.setdefault(l, [])
        ep_to_run[l] = idx
        if r != l:
            adj.setdefault(r, [])
            ep_to_run[r] = idx
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    visited: set[int] = set()
    cycle_runs: list[tuple[int, int]] = []
    cur_ri, cur_in = 0, tokens[0][0]
    while len(visited) < len(tokens):
        visited.add(cur_ri)
        l, r = tokens[cur_ri]
        orient = 1 if cur_in == l else -1
        cur_out = r if orient == 1 else l
        cycle_runs.append((cur_ri, orient))
        nxt = next(((ep_to_run[nb], nb) for nb in adj[cur_out] if ep_to_run[nb] not in visited), None)
        if nxt is None:
            break
        cur_ri, cur_in = nxt
    run_vals: dict[int, list[int]] = {}
    v = 0
    for ri, orient in cycle_runs:
        l, r = tokens[ri]
        L = 1 if l == r else blk_len
        seq = list(range(v, v + L))
        v += L
        if orient == -1:
            seq.reverse()
        run_vals[ri] = seq
    return [x for ri in range(len(tokens)) for x in run_vals[ri]]


class TestStandaloneSorter13_8(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sorter = StandaloneSorter()

    def test_clean_flip_output_and_tight_barrier_witnesses(self):
        # Reviewer check: trivial k<=1 and cancelling (k, k) pairs are eliminated
        fl = self.sorter.sort([0, 1, 4, 2, 7, 8, 3, 5, 6])
        self.assertEqual(len(fl), 8)
        self.assertTrue(all(2 <= k <= 9 for k in fl))
        self.assertTrue(all(fl[i] != fl[i + 1] for i in range(len(fl) - 1)))

        # Two tight two-weight barrier stacks: 3a + b >= 7 and 5a - b >= 6 => 8a >= 13
        p1 = [2, 3, 9, 11, 10, 0, 1, 7, 5, 6, 12, 8, 13, 14, 4]
        nxt1, ep1, _ = self.sorter.one_episode(p1)
        self.assertEqual(phi_of(p1)[1:], (5, 5))
        self.assertEqual(phi_of(nxt1)[1:], (2, 4))
        self.assertEqual(len(ep1), 7)
        self.assertLessEqual(len(self.sorter.sort(p1)), bound_for_n(len(p1)))

        p2 = [9, 10, 4, 11, 2, 5, 6, 1, 3, 7, 8, 0, 12]
        nxt2, ep2, _ = self.sorter.one_episode(p2)
        self.assertEqual(phi_of(p2)[1:], (5, 4))
        self.assertEqual(phi_of(nxt2)[1:], (0, 5))
        self.assertEqual(len(ep2), 6)
        self.assertLessEqual(len(self.sorter.sort(p2)), bound_for_n(len(p2)))

        # Smart-finish concrete check (n=9 bound is 15; drops from 16 to 12!)
        fl_fin = self.sorter.sort([0, 3, 7, 5, 2, 6, 8, 4, 1])
        self.assertLessEqual(len(fl_fin), 12)
        self.assertLessEqual(len(fl_fin), bound_for_n(9))

        # Concrete replay of ALL 494 smart-finish patterns at 3 distinct block-length assignments!
        fcert = json.loads(FINISH_CERT_PATH.read_text())
        for idx, (pkey, word) in enumerate(fcert["patterns"].items()):
            pieces = json.loads(pkey)
            for mult in (2, 3, 5):
                # Assign length 1 to true singletons (s == 0), varied length >= 1 to signed pieces
                rk_lens = {}
                for r, s in pieces:
                    rk_lens[r] = 1 if s == 0 else (mult + (r % 2))
                # Build integer intervals in rank order 0..P-1
                intervals = {}
                cur_v = 0
                for r in range(len(pieces)):
                    L = rk_lens[r]
                    intervals[r] = list(range(cur_v, cur_v + L))
                    cur_v += L
                pi = []
                lengths = []
                for r, s in pieces:
                    iv = intervals[r] if s != -1 else list(reversed(intervals[r]))
                    pi.extend(iv)
                    lengths.append(len(iv))
                flips = execute_piece_word(lengths, word)
                cur = list(pi)
                for k in flips:
                    cur[:k] = cur[:k][::-1]
                self.assertEqual(cur, list(range(len(pi))))
                self.assertLessEqual(len(flips), len(word))

    def test_exhaustive_small_n_1_through_8(self):
        total = 0
        for n in range(1, 9):
            for p in itertools.permutations(range(n)):
                flips = self.sorter.sort(list(p))
                self.assertLessEqual(len(flips), bound_for_n(n))
                total += 1
        self.assertEqual(total, 46233)

    def test_random_n_9_through_500(self):
        rng = random.Random(20261211)
        for n, trials in [(9, 500), (12, 500), (25, 300), (50, 200), (100, 150), (200, 100), (500, 25)]:
            for _ in range(trials):
                p = list(range(n))
                rng.shuffle(p)
                flips = self.sorter.sort(p)
                self.assertLessEqual(len(flips), bound_for_n(n))

    def test_adversarial_long_blocks_and_gadgets(self):
        rng = random.Random(20261211)
        adv = make_adversarial_perms(rng)
        self.assertGreaterEqual(len(adv), 200)
        for _, p in adv:
            flips = self.sorter.sort(p)
            self.assertLessEqual(len(flips), bound_for_n(len(p)))

    def test_all_180_root_prestates_exact_dispatch(self):
        tested = verify_all_180_prestates(self.sorter)
        self.assertEqual(tested, 376)

    def test_concrete_replay_of_all_3446_certificate_leaves(self):
        cert = json.loads(CERT_PATH.read_text())
        leaves: list[dict] = []

        def collect(node):
            if not isinstance(node, dict):
                return
            if node.get("kind") == "leaf":
                leaves.append(node)
                return
            for v in node.values():
                if isinstance(v, dict):
                    collect(v)

        collect(cert)
        self.assertEqual(len(leaves), 3446)

        for idx, leaf in enumerate(leaves):
            toks = tuple(None if t is None else (int(t[0]), int(t[1])) for t in leaf["tokens"])
            edg = frozenset(norm_edge(int(u), int(v)) for u, v in leaf["edges"])
            cuts = leaf["cuts"]
            if leaf["cycle"]:
                pi = _realize_spanning_cycle(toks, edg, blk_len=3)
                runs = maximal_runs(pi)
                obj_slices = [[i] for i in range(len(runs))]
            else:
                pi = realize_symbolic_state(toks, edg, blk_len=3, filler_pad=1, seed=idx * 37 + 3)
                runs = maximal_runs(pi)
                obj_slices = []
                cur_ri = 0
                for t in toks:
                    if t is None:
                        obj_slices.append([cur_ri])
                        cur_ri += 1
                    else:
                        obj_slices.append([cur_ri])
                        cur_ri += 1
            flips = execute_symbolic_cuts(runs, toks, edg, obj_slices, cuts)
            cur = list(pi)
            for k in flips:
                self.assertTrue(2 <= k <= len(cur))
                cur[:k] = cur[:k][::-1]
            phi0, _, _ = phi_of(pi)
            phi1, _, _ = phi_of(cur)
            self.assertLess(len(maximal_runs(cur)), len(runs))
            self.assertLessEqual(C * len(flips) + phi1, phi0)


if __name__ == "__main__":
    unittest.main()
