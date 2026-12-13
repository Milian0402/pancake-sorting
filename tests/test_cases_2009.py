"""Offline regression tests for the external research input."""

import contextlib
import gzip
import hashlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import cases_2009 as importer


class InputTests(unittest.TestCase):
    def setUp(self):
        self.raw = b"synthetic test input\n" * 8
        self.data = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(importer, "DATA", self.data))
        self.enterContext(patch.multiple(
            importer.cert,
            EXPECTED_SIZE=len(self.raw),
            EXPECTED_SHA256=hashlib.sha256(self.raw).hexdigest(),
        ))

    def read(self, payload):
        return importer.read_source(io.BytesIO(payload))

    def test_text_and_recompressed_inputs(self):
        self.assertEqual(self.read(self.raw), self.raw)
        for level in (0, 1, 9):
            self.assertEqual(self.read(gzip.compress(self.raw, compresslevel=level)), self.raw)

    def test_reject_invalid_or_oversize_payloads(self):
        for bad in (
            b"<html>not a case file</html>", self.raw[:-1], b"X" + self.raw[1:],
            self.raw + b"\n", self.raw * 3, gzip.compress(self.raw * 1000), gzip.compress(self.raw)[:-3],
        ):
            with self.subTest(length=len(bad)), self.assertRaises((ValueError, EOFError, OSError)):
                self.read(bad)

    def test_cache_requires_gzip(self):
        target = self.data / importer.SOURCE
        target.write_bytes(self.raw)
        with self.assertRaisesRegex(ValueError, "must be gzip"):
            importer.local_source(target)

    def test_check_does_not_create_files(self):
        with self.assertRaisesRegex(ValueError, "missing"):
            importer.install({"test.tsv": b"data"}, check_only=True)
        self.assertFalse(list(self.data.iterdir()))

    def test_conflict_prevents_partial_write(self):
        existing = self.data / "old.tsv"
        existing.write_bytes(b"untouched")
        with self.assertRaisesRegex(ValueError, "differs"):
            importer.install({"new.tsv": b"new", existing.name: b"bad"}, check_only=False)
        self.assertEqual(existing.read_bytes(), b"untouched")
        self.assertFalse((self.data / "new.tsv").exists())

    def test_reject_symlink(self):
        path = self.data / "link.tsv"
        path.symlink_to(self.data / "target.tsv")
        with self.assertRaisesRegex(ValueError, "symbolic link"):
            importer.install({path.name: b"bad"}, check_only=False)
        self.assertFalse(path.exists())

    def test_reject_changed_recipe_or_missing_output(self):
        for tables in ({}, {"unlisted.tsv": b""}):
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                importer.check_tables(tables)

    def test_verified_cache_used_without_network(self):
        target = self.data / importer.SOURCE
        original = gzip.compress(self.raw, compresslevel=1)
        target.write_bytes(original)
        self.enterContext(patch.object(importer, "reconstruct", return_value={"test.tsv": b"ok"}))
        self.enterContext(patch.object(importer, "check_tables"))
        network = self.enterContext(patch.object(importer, "download"))
        self.enterContext(contextlib.redirect_stdout(io.StringIO()))
        for mode in ("--download", "--check"):
            with patch("sys.argv", ["cases_2009.py", mode]):
                importer.main()
        network.assert_not_called()
        self.assertEqual(target.read_bytes(), original)
        self.assertEqual((self.data / "test.tsv").read_bytes(), b"ok")

    def test_unavailable_archive_writes_nothing(self):
        with patch("urllib.request.build_opener") as build:
            build.return_value.open.side_effect = TimeoutError("offline")
            with self.assertRaisesRegex(ValueError, "saved copy"):
                importer.download()
        self.assertFalse(list(self.data.iterdir()))


if __name__ == "__main__":
    unittest.main()
