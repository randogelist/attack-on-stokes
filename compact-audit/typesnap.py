from pathlib import Path
w=Path('/var/tmp/ahvr-tree-compact-reduction');s=(w/'compact-types.py').read_text();i=s.index("s='''")
exec(s[:i])
if a=='smoke':pak=old
target=r/'types-baseline';target.mkdir(exist_ok=True)
env={**os.environ,'LEAN_PATH':':'.join(map(str,[target,pak/'packages/GRH/.lake/build/lib/lean']+[p/'.lake/build/lib/lean' for p in (old/'.lake/packages').iterdir()]))}
ls=(r/'compact-types-old.tsv').read_text().splitlines();names=target/'decls'
if a=='old':
 mode='full' if 'full' in sys.argv else 'sample'
 names.write_text('\n'.join(dict.fromkeys(l.split('\t')[1] for l in ls if mode=='full' or l.startswith('Main\t')))+'\n')
f=target/('CompactOriginalTypes.lean' if a=='old' else 'Check.lean')
out=target/'results'
if a=='old':
 src='''import Mathlib
import Main
import Lean
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let ns := (\u2190 IO.FS.readFile "@@NAMES@@").splitOn "\\n"
  for n in ns do
    if n.isEmpty then continue
    let env \u2190 getEnv
    let some ci := env.find? n.toName | throwError "missing {n}"
    let nm := Name.str `CompactTypeSnapshot n
    addDecl <| .axiomDecl {name := nm, levelParams := ci.levelParams, type := ci.type, isUnsafe := ci.isUnsafe}
'''
else:
 src='''import CompactOriginalTypes
import Lean
open Lean Meta Elab Command
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let ns := (\u2190 IO.FS.readFile "@@NAMES@@").splitOn "\\n"
  let d \u2190 IO.FS.Handle.mk "@@RESULTS@@" .write
  let env \u2190 getEnv
  let mut checked : Nat := 0
  for n in ns do
    if n.isEmpty then continue
    let ci? := env.find? n.toName
    if ci?.isNone then
      d.putStrLn s!"Missing {n}"
      continue
    let ci := ci?.get!
    let nm := Name.str `CompactTypeSnapshot n
    let some c := env.find? nm | throwError "missing snapshot {n}"
    checked := checked + 1
    let us := ci.levelParams.map Level.param
    let ok := c.levelParams.length == us.length
    if !ok then d.putStrLn s!"Universes differ {n}" else
      let t := c.type.instantiateLevelParams c.levelParams us
      let ok \u2190 withTransparency .all <| isDefEq t ci.type
      if !ok then d.putStrLn s!"Type differs {n}"
  logInfo m!"Compared {checked} public declaration types"
'''
src=src.replace(chr(92)+chr(96),chr(96)).replace('@@NAMES@@',str(names)).replace('@@RESULTS@@',str(out))
if a!='old':
 for ln in ls:
  if ln.startswith('Main\t'): src+='\n#print axioms '+ln.split('\t')[1]+'\n'
f.write_text(src)
cmd=['/opt/lean/toolchains/lean-4.33.0-linux/bin/lean','-j1','--tstack=400000','--root='+str(target)]
if a=='old':cmd+=['-o',str(f.with_suffix('.olean'))]
res=sp.run(['taskset','-c','8',*cmd,str(f)],cwd=target,env=env);raise SystemExit(res.returncode)