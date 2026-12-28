"""Compare public Lean declarations from two separately built module trees."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


PROBE = """
import Lean
{imports}
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules : List String := {modules}
  for mod in env.header.moduleNames do
    unless modules.contains mod.toString do continue
    let some idx := env.getModuleIdx? mod | throwError "missing module"
    for name in env.header.moduleData[idx]!.constNames do
      if name.isInternal || env.getModuleIdxFor? name != some idx then continue
      let info ← getConstInfo name
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "definition"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | .quotInfo _ => "quotient"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
      let body := match info with
        | .defnInfo val => reprStr val.value
        | _ => ""
      let axioms ← collectAxioms name
      let row := Json.mkObj [("owner", toJson mod.toString), ("name", toJson name.toString),
        ("kind", toJson kind), ("unsafe", toJson info.isUnsafe), ("universes", toJson (reprStr info.levelParams)),
        ("type", toJson (reprStr info.type)), ("body", toJson body),
        ("axioms", toJson (axioms.toList.map Name.toString))]
      liftIO <| IO.println ("LEAN_API " ++ row.compress)
"""


def snapshot(lean, library, dependencies, modules):
    imports = []
    for module in modules:
        if not re.fullmatch(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", module):
            raise ValueError(f"Invalid module name {module!r}")
        file = library.joinpath(*module.split(".")).with_suffix(".olean")
        if not file.is_file():
            raise ValueError(f"Missing compiled module {file}")
        imports.append("import " + module)
    probe = PROBE.format(imports="\n".join(imports), modules=json.dumps(modules))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [library, *dependencies])))
    run = subprocess.run([lean, "--stdin"], input=probe, encoding="utf-8", cwd=library, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if run.returncode:
        raise RuntimeError(run.stdout[-5000:] + run.stderr[-5000:])
    records = {}
    for line in run.stdout.splitlines():
        if not line.startswith("LEAN_API "):
            continue
        row = json.loads(line.removeprefix("LEAN_API "))
        name = row.pop("name")
        if row["owner"] not in modules:
            raise ValueError(f"Unexpected declaration {name}")
        row["axioms"].sort()
        if name in records and records[name] != row:
            raise ValueError(f"Conflicting declarations for {name}")
        records[name] = row
    missing = set(modules) - {row["owner"] for row in records.values()}
    if missing:
        raise ValueError(f"No public declarations found for {sorted(missing)}")
    return records


def compare(original, candidate):
    baseline_axioms = {axiom for row in original.values() for axiom in row["axioms"]}
    for name, old in original.items():
        if name not in candidate:
            raise ValueError(f"Removed public declaration {name}")
        new = candidate[name]
        changed = [key for key in old if old[key] != new[key]]
        if changed:
            raise ValueError(f"{name} changed {', '.join(changed)}")
    for name, row in candidate.items():
        if "sorryAx" in row["axioms"] or (name not in original and row["kind"] == "axiom"):
            raise ValueError(f"Unverified or newly axiomatic declaration {name}")
        if name not in original and not set(row["axioms"]).issubset(baseline_axioms):
            raise ValueError(f"New declaration {name} uses additional axioms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path, help="Pinned lean executable")
    parser.add_argument("--baseline", required=True, type=Path, help="Original compiled library root")
    parser.add_argument("--candidate", required=True, type=Path, help="Simplified compiled library root")
    parser.add_argument("--dependency", action="append", default=[], type=Path, help="Shared compiled dependency root")
    parser.add_argument("--module", action="append", required=True, help="Original module to compare (repeatable)")
    parser.add_argument("--candidate-module", action="append", default=[],
                        help="Also audit declarations in this new helper module (repeatable)")
    parser.add_argument("--report", type=Path, help="Write an optional machine-readable comparison receipt")
    args = parser.parse_args()
    baseline, candidate = args.baseline.resolve(), args.candidate.resolve()
    if baseline == candidate:
        parser.error("Use separately built library directories")
    deps = [path.resolve() for path in args.dependency]
    lean = args.lean.resolve()
    original = snapshot(lean, baseline, deps, args.module)
    simplified = snapshot(lean, candidate, deps, [*args.module, *args.candidate_module])
    compare(original, simplified)
    print(f"Matched {len(original)} public declarations across {len(args.module)} compiled modules.")
    if args.report:
        # Compare complete expressions above; keep the persistent receipt compact.
        mapped = []
        for name, row in sorted(original.items()):
            material = {key: row[key] for key in ("owner", "kind", "unsafe", "axioms")}
            for key in ("universes", "type", "body"):
                if row[key]:
                    material[key + "_sha256"] = hashlib.sha256(row[key].encode()).hexdigest()
            mapped.append(dict(name=name, **material))
        compiler = subprocess.check_output([args.lean.resolve(), "--version"], encoding="utf-8").strip()
        binaries = {}
        for module in args.module:
            relative = Path(*module.split(".")).with_suffix(".olean")
            binaries[module] = {stage: hashlib.sha256((lib / relative).read_bytes()).hexdigest()
                                for stage, lib in (("baseline_sha256", baseline), ("candidate_sha256", candidate))}
        for module in args.candidate_module:
            relative = Path(*module.split(".")).with_suffix(".olean")
            binaries[module] = {"candidate_sha256": hashlib.sha256((candidate / relative).read_bytes()).hexdigest()}
        payload = dict(compiler=compiler, modules=args.module, compiled_modules=binaries, matched=mapped,
                       additional_declarations=sorted(simplified.keys() - original.keys()))
        args.report.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
