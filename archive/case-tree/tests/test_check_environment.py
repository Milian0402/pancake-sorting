from __future__ import annotations

import check_environment


def test_lean_version_must_match_pinned_release_exactly(tmp_path, monkeypatch) -> None:
    (tmp_path / "lean-toolchain").write_text("leanprover/lean4:v4.30.0-rc2\n")

    for version, matches in [
        ("Lean (version 4.30.0-rc2, commit abc)", True),
        ("Lean (version 4.30.0-rc20, commit abc)", False),
        ("Lean (version 4.30.0-rc2-extra, commit abc)", False),
        ("unreadable", False),
    ]:
        monkeypatch.setattr(check_environment, "command_version", lambda _: version)
        report = check_environment.build_report(tmp_path)
        assert report["lean_matches_pin"] is matches
