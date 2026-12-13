"""Unit tests for Gate 1 (Lean 4 formal proof) and Gate 2 (unconditional zero-trust certificate audit)."""
from __future__ import annotations

import copy
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from audit_13_8_certificate import (
    CERT_PATH,
    FINISH_CERT_PATH,
    REPO_ROOT,
    VerificationError,
    audit_certificate,
    audit_finish_certificate,
    verify_lean,
)


class TestCertificateAudit(unittest.TestCase):
    def test_zero_trust_symbolic_certificate_audit(self):
        summary = audit_certificate()
        self.assertEqual(summary["prestates"], 180)
        self.assertEqual(summary["stats"]["node:leaf"], 3446)
        self.assertEqual(summary["stats"]["node:observe"], 179)
        self.assertEqual(summary["stats"]["node:gap_peek"], 19)
        self.assertEqual(summary["stats"]["node:impossible_adjacent"], 58)
        self.assertEqual(summary["stats"]["node:terminal_3run_n5"], 1)
        self.assertGreaterEqual(summary["min_slack"], 0)
        self.assertGreaterEqual(summary["min_contractions"], 1)
        self.assertLessEqual(summary["max_depth"], 16)

        fsum = audit_finish_certificate()
        self.assertEqual(fsum["qualifying_leaves"], 26)
        self.assertEqual(fsum["unique_patterns"], 494)
        self.assertLessEqual(fsum["max_finish_flips"], 15)

    def test_corrupted_certificate_fails_even_under_python_dash_O(self):
        """Regression test: replacing a paying leaf with a no-op OR dropping an observe outcome
        MUST be rejected even when Python runs with `-O` (which strips `assert` statements)."""
        orig = json.loads(CERT_PATH.read_text())
        auditor = REPO_ROOT / "src" / "audit_13_8_certificate.py"

        with tempfile.TemporaryDirectory() as tmpdir:
            # 1. Corrupt a paying leaf into a no-op cut `[1]`
            bad_leaf = copy.deepcopy(orig)
            first_key = next(iter(bad_leaf["section_6_7"]["3-6"]))
            bad_leaf["section_6_7"]["3-6"][first_key]["cuts"] = [1]
            bad_leaf["section_6_7"]["3-6"][first_key]["depth"] = 1
            bad_leaf["section_6_7"]["3-6"][first_key]["slack"] = -8
            bad_leaf["section_6_7"]["3-6"][first_key]["contractions"] = 0
            p1 = Path(tmpdir) / "bad_leaf.json"
            p1.write_text(json.dumps(bad_leaf))

            with self.assertRaises(VerificationError):
                audit_certificate(p1)
            res1 = subprocess.run(
                [sys.executable, "-O", str(auditor), "--skip-lean", "--cert", str(p1)],
                capture_output=True, text=True, check=False,
            )
            self.assertNotEqual(res1.returncode, 0, "Auditor under `python -O` failed to reject corrupted leaf!")

            # 2. Drop a required child from an `observe` node
            bad_obs = copy.deepcopy(orig)
            obs_children = bad_obs["empty_Y"]["3"]["children"]
            del obs_children[next(iter(obs_children))]
            p2 = Path(tmpdir) / "bad_obs.json"
            p2.write_text(json.dumps(bad_obs))

            with self.assertRaises(VerificationError):
                audit_certificate(p2)
            res2 = subprocess.run(
                [sys.executable, "-O", str(auditor), "--skip-lean", "--cert", str(p2)],
                capture_output=True, text=True, check=False,
            )
            self.assertNotEqual(res2.returncode, 0, "Auditor under `python -O` failed to reject missing observe outcome!")

            # 3. Corrupt a smart-finish pattern word
            bad_fin = json.loads(FINISH_CERT_PATH.read_text())
            fk = next(iter(bad_fin["patterns"]))
            bad_fin["patterns"][fk] = [1]
            p3 = Path(tmpdir) / "bad_fin.json"
            p3.write_text(json.dumps(bad_fin))

            with self.assertRaises(VerificationError):
                audit_finish_certificate(CERT_PATH, p3)
            res3 = subprocess.run(
                [sys.executable, "-O", str(auditor), "--skip-lean", "--finish-cert", str(p3)],
                capture_output=True, text=True, check=False,
            )
            self.assertNotEqual(res3.returncode, 0, "Auditor under `python -O` failed to reject corrupted finish pattern!")

    def test_rejects_unverified_finish_keys(self):
        cert = json.loads(FINISH_CERT_PATH.read_text())
        # This is the ordinary finish for [0, 1, 3, 2]. The sorter would prefer
        # the empty word over the valid three flips and then fail its replay.
        key = "[[0,1],[1,-1]]"
        self.assertNotIn(key, cert["patterns"])
        cert["patterns"][key] = []
        with tempfile.TemporaryDirectory() as tmpdir:
            path = Path(tmpdir) / "extra_finish.json"
            path.write_text(json.dumps(cert))
            with self.assertRaisesRegex(VerificationError, "exactly 494 finish patterns"):
                audit_finish_certificate(CERT_PATH, path)

    def test_dispatch_indices_must_be_integers(self):
        cert = json.loads(CERT_PATH.read_text())

        def find_node(node, kind):
            if isinstance(node, dict):
                if node.get("kind") == kind:
                    return node
                for child in node.values():
                    found = find_node(child, kind)
                    if found is not None:
                        return found
            return None

        with tempfile.TemporaryDirectory() as tmpdir:
            path = Path(tmpdir) / "bad_index.json"
            for kind, field in (("observe", "endpoint"), ("gap_peek", "gap_index")):
                node = find_node(cert, kind)
                self.assertIsNotNone(node)
                original = node[field]
                for value in (str(original), float(original), True):
                    with self.subTest(field=field, value=value):
                        node[field] = value
                        path.write_text(json.dumps(cert))
                        with self.assertRaisesRegex(VerificationError, f"integer {field}"):
                            audit_certificate(path)
                node[field] = original

    def test_lean4_formal_proof(self):
        if shutil.which("lean") is None:
            self.skipTest("Lean 4 toolchain not installed on PATH")
        verify_lean()


if __name__ == "__main__":
    unittest.main()
