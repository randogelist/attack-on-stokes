"""Compare the public declaration types of built original and reduced compact GRH packages."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


from workspace import PACKET, build_libraries, check_pair


SOURCES = Path(__file__).resolve().with_name("compact_types")
MATCHERS = SOURCES.parents[1] / "evidence/compact-matcher-renames.tsv"


def check(original, reduced, lean):
    original, reduced = original.resolve(strict=True), reduced.resolve(strict=True)
    check_pair(original, reduced, lean)
    original_paths = build_libraries(original / PACKET)
    reduced_paths = build_libraries(reduced / PACKET)
    with tempfile.TemporaryDirectory(prefix="compact-declarations-") as directory:
        work = Path(directory)
        shutil.copyfile(original / PACKET / "lean-toolchain", work / "lean-toolchain")
        shutil.copyfile(MATCHERS, work / MATCHERS.name)
        for source in SOURCES.glob("*.lean"):
            shutil.copyfile(source, work / source.name)

        def run(module, paths, *, snapshot=False):
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *paths])))
            args = [lean, "-j1", "--tstack=400000"]
            if snapshot:
                args.extend(["-o", module + ".olean"])
            subprocess.run([*args, module + ".lean"], cwd=work, env=env, check=True)

        run("CompactSnapshot", original_paths, snapshot=True)
        run("OldAdelicData", original_paths, snapshot=True)
        run("VerifyCompactTypes", reduced_paths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path, help="original materialized export root")
    parser.add_argument("reduced", type=Path, help="reduced materialized export root")
    parser.add_argument("--lean", default="lean", help="Lean executable from the pinned toolchain")
    args = parser.parse_args()
    # Resolve relative executable paths before running within the isolated workspace.
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error(f"Lean executable not found: {args.lean}")
    check(args.original, args.reduced, str(Path(lean).absolute()))
