"""Stage the viscosity-union modules in an existing cached Modified NSE overlay."""

import argparse
import copy
import fcntl
import json
import os
from pathlib import Path
import re
import stat
import sys
import tempfile
import tomllib


TARGET = "ModifiedNSEViscosityUnionChecks"
CANDIDATE_MODULES = {TARGET, *("ModifiedNSE." + name for name in (
    "DimensionCoverage", "DimensionInitial", "GalerkinExistence", "LatticeMoments",
    "ViscosityUnion", "WienerBootstrap", "WienerConvolution",
))}
NAME = r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*"
IMPORT = re.compile(rf"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?({NAME})\b")


def module_path(root, name):
    return root.joinpath(*name.split(".")).with_suffix(".lean")


def imports(path):
    return IMPORT.findall(path.read_text(encoding="utf-8-sig"))


def stage_if_changed(path, data):
    if path.is_file() and path.read_bytes() == data:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    permissions = stat.S_IMODE(path.stat().st_mode) if path.exists() else 0o644
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as output:
        temp = Path(output.name)
        try:
            output.write(data)
            output.flush()
            os.fchmod(output.fileno(), permissions)
            os.replace(temp, path)
        finally:
            temp.unlink(missing_ok=True)
    return True


def extend_configuration(config, names):
    parsed = tomllib.loads(config)
    if parsed.get("name") != "modified_nse_overlay":
        raise ValueError("Expected the cached Modified NSE overlay.")
    libs = parsed.get("lean_lib", [])
    index, = [i for i, lib in enumerate(libs) if lib.get("name") == "ModifiedNSEBundle"]
    lib = libs[index]
    if lib.get("srcDir") != "src" or not isinstance(lib.get("globs"), list):
        raise ValueError("Expected the src directory and explicit module globs in ModifiedNSEBundle.")
    globs = lib["globs"]

    def covered(name, glob):
        return name == glob or (
            glob.endswith((".+", ".*")) and (
                name.startswith(glob[:-1]) or glob.endswith(".*") and name == glob[:-2]
            )
        )

    add = sorted(name for name in names if not any(covered(name, glob) for glob in globs))
    if not add:
        return config
    headers = list(re.finditer(r"(?m)^[ \t]*\[\[lean_lib\]\][ \t]*\r?$", config))
    if len(headers) != len(libs):
        raise ValueError("Cannot locate the ModifiedNSEBundle configuration table.")
    start = headers[index].end()
    next_table = re.search(r"(?m)^[ \t]*\[", config[start:])
    stop = start + next_table.start() if next_table else len(config)
    match = re.search(r"(?ms)^[ \t]*globs[ \t]*=[ \t]*\[([^\]]*)\]", config[start:stop])
    if not match:
        raise ValueError("Cannot locate the explicit Lake glob array.")
    position = start + match.end() - 1
    comma = ", " if globs and not match.group(1).rstrip().endswith(",") else ""
    updated = config[:position] + comma + ", ".join(map(json.dumps, add)) + config[position:]
    expected = copy.deepcopy(parsed)
    expected["lean_lib"][index]["globs"].extend(add)
    if tomllib.loads(updated) != expected:
        raise ValueError("Could not preserve the installed Lake configuration.")
    return updated


def prepare(project, supplied):
    project = project.resolve(strict=True)
    source = project / "src"
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.0":
        raise ValueError("Expected the pinned Lean 4.33.0 project.")
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    if not any(dep.get("name") == "material" and dep.get("type") == "path"
               for dep in manifest.get("packages", [])):
        raise ValueError("Expected the cached material path dependency.")
    payloads = {}

    def collect(name):
        if name in payloads:
            return
        path = module_path(supplied, name)
        installed = module_path(source, name)
        if name not in CANDIDATE_MODULES:
            if name.startswith("ModifiedNSE.") and not installed.is_file():
                raise ValueError(f"Missing installed baseline source for {name}.")
            if path.is_file() and installed.is_file():
                if path.read_text(encoding="utf-8-sig") != installed.read_text(encoding="utf-8-sig"):
                    raise ValueError(f"Installed baseline source differs for {name}.")
            return
        if not path.is_file():
            raise ValueError(f"Missing package source for {name}.")
        payloads[name] = path.read_bytes()
        for dep in imports(path):
            collect(dep)

    collect(TARGET)
    raw_config = (project / "lakefile.toml").read_bytes()
    marker = b"\xef\xbb\xbf" if raw_config.startswith(b"\xef\xbb\xbf") else b""
    config = extend_configuration(raw_config.decode("utf-8-sig"), payloads)
    changed = sum(stage_if_changed(module_path(source, name), data) for name, data in payloads.items())
    stage_if_changed(project / "lakefile.toml", marker + config.encode("utf-8"))
    print(f"Prepared {len(payloads)} candidate modules. Updated {changed} source files.")
    print(f"Authorized Netcup build target: +{TARGET}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path, help="Configured cached Modified NSE overlay")
    args = parser.parse_args()
    lock = os.open(args.project, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(lock, fcntl.LOCK_EX)
        prepare(args.project, Path(__file__).resolve().parent / "src")
    finally:
        os.close(lock)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError) as err:
        detail = re.sub(r"(?i)(?<![0-9a-f])[0-9a-f]{12,}(?![0-9a-f])", "[revision]", str(err))
        sys.exit("Preparation failed: " + detail)
