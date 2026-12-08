#!/usr/bin/env bash
set -euo pipefail

EXPECTED_TOOLCHAIN="leanprover/lean4:v4.33.0"
HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
NATIVE_PACKAGE="$HERE/native-foundation"
MATHLIB_SOURCE="$ROOT/LeanCutout/NativeMathlib/MMSMFoundation"
SOURCE_PINS="$ROOT/LeanCutout/NativeMathlib/Mathlib433/SOURCE_PINS.json"

fail() {
  printf 'FRESH_ZETA7_BUILD_BLOCKED: %s\n' "$*" >&2
  exit 2
}

[[ -f "$HERE/lean-toolchain" ]] || fail "missing package lean-toolchain"
[[ "$(tr -d '\r\n' < "$HERE/lean-toolchain")" == "$EXPECTED_TOOLCHAIN" ]] ||
  fail "unexpected package Lean toolchain"
[[ -f "$NATIVE_PACKAGE/lakefile.toml" ]] || fail "missing native-foundation lakefile"
[[ -f "$NATIVE_PACKAGE/lake-manifest.json" ]] || fail "missing native-foundation lock"
[[ -f "$NATIVE_PACKAGE/lean-toolchain" ]] || fail "missing native-foundation toolchain"
[[ "$(tr -d '\r\n' < "$NATIVE_PACKAGE/lean-toolchain")" == "$EXPECTED_TOOLCHAIN" ]] ||
  fail "native-foundation toolchain differs"
[[ -d "$MATHLIB_SOURCE/Mathlib" ]] || fail "missing vendored MMSMFoundation/Mathlib"
[[ -f "$SOURCE_PINS" ]] || fail "missing pinned Mathlib source record"

python3 - "$HERE" "$NATIVE_PACKAGE" "$MATHLIB_SOURCE" "$SOURCE_PINS" <<'PY'
import json
import re
import sys
from pathlib import Path

package, native, source, pins_path = map(Path, sys.argv[1:])
manifest = json.loads((native / "lake-manifest.json").read_text())
if manifest.get("packages") != []:
    raise SystemExit("native-foundation must have no external Lake dependencies")

lakefile = (native / "lakefile.toml").read_text()
if "restoreAllArtifacts" in lakefile:
    raise SystemExit("native-foundation must not restore precompiled artifacts")
if 'srcDir = "../../LeanCutout/NativeMathlib/MMSMFoundation"' not in lakefile:
    raise SystemExit("native-foundation source directory does not match the vendored tree")

pins = json.loads(pins_path.read_text())
if pins.get("toolchain") != "leanprover/lean4:v4.33.0":
    raise SystemExit("native source pin toolchain mismatch")
if pins.get("revisions", {}).get("mathlib") != "db584cd6d46c92f209a44c0f1c829460d327499d":
    raise SystemExit("unexpected Mathlib source revision")

expected_dependency = {
    "name": "Zeta7NativeMathlib433",
    "type": "path",
    "dir": "native-foundation",
}
project_manifest = json.loads((package / "lake-manifest.json").read_text())
deps = project_manifest.get("packages", [])
if len(deps) != 1 or any(deps[0].get(k) != v for k, v in expected_dependency.items()):
    raise SystemExit("project lock does not match package-local native-foundation")

imports = set()
for file in package.rglob("*.lean"):
    if ".lake" in file.parts:
        continue
    for line in file.read_text(encoding="utf-8").splitlines():
        match = re.match(r"^\s*import\s+(.+?)\s*$", line)
        if match:
            imports.update(x for x in match.group(1).split() if x.startswith("Mathlib."))

missing = []
for module in sorted(imports):
    rel = Path(*module.split(".")).with_suffix(".lean")
    if not (source / rel).is_file():
        missing.append(module)
if missing:
    raise SystemExit("missing vendored Mathlib source: " + ", ".join(missing))

for build_dir in (package / ".lake" / "build", native / ".lake" / "build"):
    if build_dir.exists():
        raise SystemExit(f"not a cold build: existing output directory {build_dir}")

print(f"FRESH_ZETA7_PREFLIGHT_PASS: {len(imports)} direct Mathlib imports present")
PY

command -v elan >/dev/null 2>&1 || fail "elan is required; install elan before running this script"
if ! elan toolchain list | grep -Fq "$EXPECTED_TOOLCHAIN"; then
  elan toolchain install "$EXPECTED_TOOLCHAIN"
fi

cd "$HERE"
unset LEAN_PATH
printf 'Using toolchain: '
lean --version
printf 'Building target: +SelfContainedZeta7:leanArts\n'
exec lake build +SelfContainedZeta7:leanArts
