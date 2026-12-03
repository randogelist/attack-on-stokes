"""Audit the noncompact public API and the compact GRH axiom sets of two native builds."""
import argparse
import json
from pathlib import Path

from inspect_sources import source_modules
from workspace import PACKET, build_libraries, check_pair, read_register, run_lean


PUBLIC_API = """
import Lean
open Lean Elab Command Meta
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut priv : Std.HashMap Name (Array Name) := {}
  if RELOCATE then
    for (n, _) in env.constants.toList do
      if let some user := privateToUserName? n then
        priv := priv.insert user ((priv.getD user #[]).push n)
  let relocate (e : Expr) := e.replace fun t => Id.run do
    let .const n levels := t | return none
    if env.contains n then return none
    let some user := privateToUserName? n | return none
    let #[unique] := priv.getD user #[] | return none
    return some (.const unique levels)
  for path in (ROWS : List String) do
    let (data, _) ← Lean.readModuleData path
    for old in data.constants do
      let n := old.name
      if isPrivateName n || n.isImplementationDetail || n.isInternalOrNum then continue
      if !(← getEnv).contains n then
        try
          let _ ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent n)
        catch _ => pure ()
      let some cur := (← getEnv).find? n
        | IO.println s!"MISSING {n}"
          continue
      let check (a b : Expr) := do
        let lhs := (relocate a).instantiateLevelParams old.levelParams (cur.levelParams.map Level.param)
        try liftTermElabM (withTransparency .all (isDefEq lhs b))
        catch err =>
          IO.println s!"UNRESOLVED {n} {← err.toMessageData.toString}"
          return false
      if !(← check old.type cur.type) then IO.println s!"TYPE {n}"
      if let .defnInfo d := old then
        if let .defnInfo c := cur then
          if !(← check d.value c.value) then IO.println s!"BODY {n}"
        else IO.println s!"KIND {n}"
      IO.println s!"AX {n} {(← Lean.collectAxioms n).qsort Name.lt}"
"""


COMPACT_AXIOMS = """import Main
import Lean
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!.toString
    if m == "Main" || m == "Statements" || m.startsWith "Lib." || m.startsWith "New." then
      for ci in env.header.moduleData[i]!.constants do
        let nm := ci.name.toString
        unless nm.startsWith "_private" || nm.contains "._" do
          let axioms := (← Lean.collectAxioms ci.name).qsort Name.lt
          IO.println ("AX	" ++ nm ++ "	" ++ String.intercalate "," (axioms.toList.map Name.toString))
"""


def noncompact_sources(baseline, register):
    compact = baseline / register["source_root_by_lake_package"]["GRH"]
    return {name: path for name, path in source_modules(baseline, register).items()
            if not path.is_relative_to(compact)}


def baseline_artifacts(baseline, modules):
    packet = baseline / PACKET
    libraries = [packet, *(f.parent for f in packet.glob("packages/*/lakefile.toml"))]
    artifacts = []
    for name in sorted(modules):
        relative = Path(".lake/build/lib/lean", *name.split(".")).with_suffix(".olean")
        hits = [lib / relative for lib in libraries if (lib / relative).is_file()]
        if len(hits) != 1:
            raise ValueError(f"{name} has {len(hits)} matching baseline artifacts")
        artifacts.append(str(hits[0]))
    return artifacts


def public_api(baseline, reduced, lean, modules):
    imports = "".join(f"import {name}\n" for name in sorted(modules))
    paths = baseline_artifacts(baseline, modules)
    program = imports + PUBLIC_API.replace("ROWS", json.dumps(paths, ensure_ascii=False))
    reports = []
    for root, relocate in [(baseline, "false"), (reduced, "true")]:
        result = run_lean(root, lean, program.replace("RELOCATE", relocate),
                          build_libraries(root / PACKET))
        report = {}
        for line in result:
            if line.startswith(("MISSING ", "TYPE ", "BODY ", "KIND ", "UNRESOLVED ")):
                raise SystemExit(f"{root}: {line}")
            if line.startswith("AX "):
                _, name, axioms = line.split(" ", 2)
                report[name] = axioms
        reports.append(report)
    old, new = reports
    if not old:
        raise ValueError("Original public declaration inventory was empty")
    for name, axioms in old.items():
        if new.get(name) != axioms:
            raise SystemExit(f"Axioms differ for {name}: {axioms} -> {new.get(name)}")
    print(f"Checked {len(old)} public names in {len(modules)} original noncompact modules.")


def compact_inventory(export, lean):
    rows = {}
    for line in run_lean(export, lean, COMPACT_AXIOMS, build_libraries(export / PACKET)):
        if line.startswith("AX\t"):
            _, name, axioms = line.split("\t")
            rows[name] = set(axioms.split(",")) if axioms else set()
    return rows


def compact_axioms(baseline, reduced, lean):
    old = compact_inventory(baseline, lean)
    if len(old) != 19214:
        raise ValueError(f"Expected 19,214 original GRH declarations, read {len(old)}")
    new = compact_inventory(reduced, lean)
    mapping = Path(__file__).resolve().parents[1] / "evidence/compact-matcher-renames.tsv"
    renames = dict(line.split("\t") for line in mapping.read_text().splitlines() if line)
    if renames.keys() - old.keys() or set(renames.values()) - new.keys():
        raise ValueError("Unknown generated matcher in the recorded rename map")
    fewer = 0
    for name, before in old.items():
        after = new.get(renames.get(name, name))
        if after is None:
            raise SystemExit(f"Missing compact declaration {name}")
        if after - before:
            raise SystemExit(f"{name} gained axioms {sorted(after - before)}")
        if after != before:
            fewer += 1
            print(f"{name} dropped axioms {sorted(before - after)}")
    print(f"Checked {len(old)} compact declarations ({len(renames)} renamed matchers). "
          f"{len(old) - fewer} kept the same axioms and {fewer} used fewer.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="release export")
    parser.add_argument("reduced", type=Path, help="reduced export")
    parser.add_argument("--scope", choices=("all", "noncompact", "compact"), default="all")
    parser.add_argument("--list-targets", action="store_true",
                        help="print the Lake build targets needed in both exports")
    parser.add_argument("--lean", default="lean", help="pinned Lean executable")
    args = parser.parse_args()
    baseline, reduced = (path.resolve(strict=True) for path in (args.baseline, args.reduced))
    modules = noncompact_sources(baseline, read_register(baseline)) if args.scope != "compact" else {}
    if args.list_targets:
        targets = set(modules)
        if args.scope != "noncompact":
            targets.add("Main")
        print(" ".join(f"+{name}:leanArts" for name in sorted(targets)))
        return
    check_pair(baseline, reduced, args.lean)
    if args.scope != "compact":
        public_api(baseline, reduced, args.lean, modules)
    if args.scope != "noncompact":
        compact_axioms(baseline, reduced, args.lean)


if __name__ == "__main__":
    main()
