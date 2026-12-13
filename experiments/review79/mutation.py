"""Mutation test using only a temporary copy of the certificate."""

from pathlib import Path
import tempfile, json, sys

if not (Path.cwd() / "src" / "audit_13_8_certificate.py").is_file():
    sys.exit("Run this historical test in the 801e1e8 checkout.")
import hashlib

if (
    hashlib.sha256(
        (Path.cwd() / "certificates/standalone_13_8_certificate.json").read_bytes()
    ).hexdigest()
    != "27863ede028ab09af0557aa063189b7ef305992ccc911ffbf3711a96251fe32e"
):
    sys.exit("Run this historical test in the 801e1e8 checkout.")
sys.path.insert(0, str(Path.cwd() / "src"))
import audit_13_8_certificate as a

data = json.loads(a.CERT_PATH.read_bytes())


def first(d):
    if not isinstance(d, dict):
        return
    if d.get("kind") == "leaf" and d["slack"] == 0:
        return d
    for v in d.values():
        u = first(v)
        if u:
            return u


node = first(data)
print("Original cuts", node["cuts"])
node["cuts"] = [1]
node["depth"] = 1
node["slack"] = -8
node["contractions"] = 0
with tempfile.TemporaryDirectory() as tmp:
    a.CERT_PATH = Path(tmp) / "test.json"
    a.CERT_PATH.write_text(json.dumps(data))
    try:
        a.audit_certificate()
        print("Accepted with __debug__ =", __debug__)
    except AssertionError as e:
        print("Rejected with __debug__ =", __debug__, str(e))
