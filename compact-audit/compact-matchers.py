from pathlib import Path
w=Path('/var/tmp/ahvr-tree-compact-reduction')
s=(w/'typesnap.py').read_text();exec(s.split("ls=(r/")[0])
f=target/'CheckMatchers.lean'
src='''import CompactOriginalTypes
import Lean
open Lean Meta Elab Command
set_option Elab.async false
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let input ← IO.FS.readFile "@@"
  let mut count : Nat := 0
  for line in input.splitOn "\\n" do
    if line.isEmpty then continue
    let [old, new] := line.splitOn "\\t" | throwError "bad TSV"
    let o ← getConstInfo (Name.str `CompactTypeSnapshot old)
    let n ← getConstInfo new.toName
    let us := n.levelParams.map Level.param
    let t := o.type.instantiateLevelParams o.levelParams us
    unless o.levelParams.length == us.length do throwError s!"universe mismatch at {old}"
    unless ← withTransparency .all <| isDefEq t n.type do throwError s!"type mismatch at {old}"
    count := count + 1
  unless count == 13 do throwError "expected thirteen"
  logInfo m!"All {count} original generated matcher types are definitionally equal under the verified new names"
'''
f.write_text(src.replace('@@',str(r/'compact-matcher-renames.tsv')))
res=sp.run(['taskset','-c','8','/opt/lean/toolchains/lean-4.33.0-linux/bin/lean','-j1',str(f)],env=env);raise SystemExit(res.returncode)
