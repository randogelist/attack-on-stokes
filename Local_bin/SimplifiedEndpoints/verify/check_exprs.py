"""Use the pinned Lean runtime to compare expressions from independent compiled environments."""

import argparse
import os
from pathlib import Path
import re
import subprocess


PROBE = """
import Lean

open Lean Elab Command in
run_cmd
  liftIO do
    let modules := (← IO.getEnv "CHECK_MODULES").get!.splitOn "," |>.map String.toName
    let imports := modules.toArray.map fun name => ({ module := name } : Import)
    let shared ← searchPathRef.get
    let readEnv := fun (key : String) => do
      let root := System.FilePath.mk (← IO.getEnv key).get!
      searchPathRef.set (root :: shared)
      importModules imports {} (loadExts := false)
    let original ← readEnv "CHECK_BASELINE"
    let candidate ← readEnv "CHECK_CANDIDATE"
    searchPathRef.set shared
    let mut total := 0
    let mut definitions := 0
    for mod in modules do
      let some oldIdx := original.getModuleIdx? mod | throw <| IO.userError s!"Missing {mod}"
      let some newIdx := candidate.getModuleIdx? mod | throw <| IO.userError s!"Missing {mod}"
      let mut names : NameSet := {}
      for name in original.header.moduleData[oldIdx]!.constNames do
        if name.isInternal || names.contains name || original.getModuleIdxFor? name != some oldIdx then
          continue
        names := names.insert name
        let some old := original.find? name | throw <| IO.userError s!"Original missing {name}"
        let some new := candidate.find? name | throw <| IO.userError s!"Candidate missing {name}"
        unless candidate.getModuleIdxFor? name == some newIdx && old.levelParams == new.levelParams &&
            old.type.equal new.type do
          throw <| IO.userError s!"Changed owner, universe binders or type of {name}"
        if let .defnInfo a := old then
          let .defnInfo b := new | throw <| IO.userError s!"Changed definition kind of {name}"
          unless a.value.equal b.value do
            throw <| IO.userError s!"Changed definition body of {name}"
          definitions := definitions + 1
      if names.isEmpty then throw <| IO.userError s!"No public declarations in {mod}"
      total := total + names.size
    IO.println s!"Expr.equal matched {total} public types and {definitions} definition bodies."
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--candidate", required=True, type=Path)
    parser.add_argument("--dependency", action="append", default=[], type=Path)
    parser.add_argument("--module", action="append", required=True)
    args = parser.parse_args()
    base, candidate = args.baseline.resolve(), args.candidate.resolve()
    if base == candidate:
        parser.error("Use separately built library directories")
    modules = list(dict.fromkeys(args.module))
    for module in modules:
        if not re.fullmatch(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", module):
            parser.error(f"Invalid import {module!r}")
        file = Path(*module.split(".")).with_suffix(".olean")
        if not all((root / file).is_file() for root in (base, candidate)):
            parser.error(f"Missing compiled module {module}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in args.dependency),
               CHECK_MODULES=",".join(modules), CHECK_BASELINE=str(base), CHECK_CANDIDATE=str(candidate))
    run = subprocess.run([args.lean.resolve(), "--stdin"], input=PROBE, encoding="utf-8", env=env)
    raise SystemExit(run.returncode)


if __name__ == "__main__":
    main()
