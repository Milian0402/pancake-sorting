"""Unit tests for Gate 1 (Lean 4 formal proof) and Gate 2 (zero-trust certificate audit)."""
from __future__ import annotations

import shutil
import unittest

from audit_13_8_certificate import audit_certificate, verify_lean


class TestCertificateAudit(unittest.TestCase):
    def test_zero_trust_symbolic_certificate_audit(self):
        summary = audit_certificate()
        self.assertEqual(summary["prestates"], 180)
        self.assertEqual(summary["stats"]["node:leaf"], 3453)
        self.assertEqual(summary["stats"]["node:observe"], 179)
        self.assertEqual(summary["stats"]["node:gap_peek"], 19)
        self.assertEqual(summary["stats"]["node:impossible_adjacent"], 51)
        self.assertEqual(summary["stats"]["node:terminal_3run_n5"], 1)
        self.assertGreaterEqual(summary["min_slack"], 0)
        self.assertGreaterEqual(summary["min_contractions"], 1)
        self.assertLessEqual(summary["max_depth"], 16)

    def test_lean4_formal_proof(self):
        if shutil.which("lean") is None:
            self.skipTest("Lean 4 toolchain not installed on PATH")
        verify_lean()


if __name__ == "__main__":
    unittest.main()
