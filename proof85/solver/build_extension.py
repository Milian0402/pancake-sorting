"""Build the optional CPython wrapper with the running interpreter's headers."""

import os
import subprocess
import sys
import sysconfig
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def build(name, destination, sources, includes=()):
    if sys.implementation.name != "cpython" or sysconfig.get_config_var("Py_GIL_DISABLED"):
        raise SystemExit("Use a standard CPython build for this optional extension.")
    paths = {sysconfig.get_path(key) for key in ("include", "platinclude")}
    if not any((Path(p) / "Python.h").is_file() for p in paths):
        raise SystemExit("Python development headers are required for this optional extension.")
    cxx = os.environ.get("CXX", "c++")
    args = [
        cxx,
        "-std=c++17",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Wpedantic",
        "-fPIC",
        "-fvisibility=hidden",
        "-ffunction-sections",
        "-fdata-sections",
    ]
    if sys.platform == "darwin":
        args += ["-bundle", "-undefined", "dynamic_lookup", "-Wl,-dead_strip"]
    elif sys.platform.startswith("linux"):
        args += ["-shared", "-Wl,--gc-sections"]
    else:
        raise SystemExit("Use macOS or Linux for this optional extension.")
    for path in [*sorted(paths), ROOT, ROOT / ".build", *includes]:
        args += ["-I", str(path)]
    output = destination / (name + sysconfig.get_config_var("EXT_SUFFIX"))
    with TemporaryDirectory(dir=destination) as folder:
        tmp = Path(folder) / output.name
        subprocess.run([*args, *sources, "-o", tmp], check=True)
        tmp.replace(output)
    print("Built", output.name)


if __name__ == "__main__":
    build("_pancake_quick", ROOT / ".build", [ROOT / "python_quick.cpp", ROOT / "pancakes.cpp"])
