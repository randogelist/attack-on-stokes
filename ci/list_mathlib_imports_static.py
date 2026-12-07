#!/usr/bin/env python3
"""Read direct Mathlib import headers from tracked regular Lean sources.

Static source census only. No Lean/Lake/kernel execution, explicit hashing,
network access, worktree traversal, symlink following or submodule checkout.
Requires Python 3.11+ and the existing copy_lean_closure header parser.
"""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from copy_lean_closure import imports

REPO = Path(__file__).resolve().parents[1]
REGISTER = "endpoints/native-imports/direct-external.tsv"


def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args])


def scope(path):
    if path.startswith(("B-Tier-Lean-Tree-Mirror/", "Spine/")):
        return "core"
    if path.startswith((
        "NativeMathlib/", "LeanCutout/NativeMathlib/", "LeanCutout/MathlibNative/",
        "LeanCutout/Nativizer", "LeanCutout/ImportClosure",
        "LeanCutout/CompilePackets/", "attack-on-zeta/NativeImports/StrongPNT/",
        "published-trcm-provenance/",
    )):
        return "vendor-or-staging"
    if path.startswith("LeanCutout/"):
        return "research-cutout"
    return "other-project-candidate"


def tracked(commit):
    regular, links = [], []
    for row in git("ls-tree", "-r", "-z", "--full-tree", commit).split(b"\0"):
        if not row:
            continue
        meta, rawpath = row.split(b"\t", 1)
        mode, kind, oid = meta.decode("ascii").split()
        path = rawpath.decode("utf-8")
        if mode in ("120000", "160000"):
            links.append({"path": path, "mode": mode, "object": oid})
        elif path.endswith(".lean") and kind == "blob" and mode in ("100644", "100755"):
            regular.append((path, oid))
    return regular, links


def scan(regular, legacy):
    groups = defaultdict(list)
    counts = Counter()
    sites = Counter()
    errors = []
    with subprocess.Popen(
        ["git", "-C", str(REPO), "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    ) as proc:
        for path, oid in regular:
            assert proc.stdin is not None and proc.stdout is not None
            proc.stdin.write((oid + "\n").encode("ascii"))
            proc.stdin.flush()
            header = proc.stdout.readline().decode("ascii").split()
            if len(header) != 3 or header[:2] != [oid, "blob"]:
                raise ValueError(f"{path}: unexpected object header {header!r}")
            size = int(header[2])
            data = proc.stdout.read(size)
            if len(data) != size or proc.stdout.read(1) != b"\n":
                raise ValueError(f"{path}: incomplete Git object")
            kind = scope(path)
            counts[kind] += 1
            try:
                names = imports(data.decode("utf-8-sig"))
            except (ValueError, UnicodeError) as err:
                errors.append({"path": path, "error": str(err)})
                continue
            for name in sorted(set(names)):
                if name == "Mathlib" or name.startswith("Mathlib."):
                    groups[(kind, name)].append(path)
                    sites[kind] += 1
        proc.stdin.close()
        if proc.wait() != 0:
            raise ValueError("git cat-file --batch failed")
    return groups, counts, sites, errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--output-dir", type=Path,
                        default=REPO / "endpoints/native-imports")
    args = parser.parse_args()
    commit = git("rev-parse", "--verify", "--end-of-options",
                 args.ref + "^{commit}").decode("ascii").strip()
    legacy_text = git("show", f"{commit}:{REGISTER}").decode("utf-8")
    legacy = {row["imported_module"] for row in csv.DictReader(
        legacy_text.splitlines(), delimiter="\t")}
    regular, links = tracked(commit)
    groups, counts, sites, errors = scan(regular, legacy)
    if errors:
        print(json.dumps({"status": "BLOCKED_HEADER_PARSE", "commit": commit,
                          "errors": errors}, indent=2), file=sys.stderr)
        return 2
    names = defaultdict(set)
    for (kind, name), paths in groups.items():
        names[kind].add(name)
    summary = {
        "status": "STATIC_TRACKED_REGULAR_SOURCE_HEADERS_ONLY",
        "source_commit": commit,
        "tracked_lean_files": len(regular),
        "files_by_scope": dict(sorted(counts.items())),
        "direct_sites_by_scope": dict(sorted(sites.items())),
        "distinct_names_by_scope": {k: len(v) for k, v in sorted(names.items())},
        "omitted_legacy_names_by_scope": {
            k: sorted(v - legacy) for k, v in sorted(names.items())
        },
        "unscanned_symlinks_and_gitlinks": links,
        "package_reachability_checked": False,
        "native_compilation_performed": False,
    }
    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tmp = Path(tmp)
        with (tmp / "source-direct-mathlib.tsv").open(
                "w", encoding="utf-8", newline="") as f:
            w = csv.writer(f, delimiter="\t", lineterminator="\n")
            w.writerow(["scope", "imported_module", "direct_sites",
                        "legacy_register_status", "caller_paths"])
            for (kind, name), paths in sorted(groups.items()):
                w.writerow([kind, name, len(paths),
                            "PRESENT_IN_LEGACY" if name in legacy else "MISSING_IN_LEGACY",
                            json.dumps(sorted(paths), ensure_ascii=False)])
        (tmp / "source-import-scan.json").write_text(
            json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        for filename in ("source-direct-mathlib.tsv", "source-import-scan.json"):
            (tmp / filename).replace(out / filename)
    print(json.dumps(summary, indent=2))
    print("STATIC_IMPORT_SCAN_COMPLETE (tracked regular source scope only)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"STATIC_IMPORT_SCAN_BLOCKED: {exc}")
