from pathlib import Path
w=Path('/var/tmp/ahvr-tree-compact-reduction')
s=(w/'typesnap.py').read_text();exec(s.split("ls=(r/")[0])
if a=='old':
 f=target/'OldAdelicData.lean'
 src='''import Main
import Lean
open Lean Meta Elab Command
def adelicStableName (n : Name) : Name := Name.str `OldAdelicProof n.toString
def adelicStableExpr (t : Expr) : Expr :=
  t.replace fun e => if let .const n us := e then
    if n.toString.startsWith "adelicSum._proof_" then some (.const (adelicStableName n) us) else none
    else none
partial def captureAdelicProof (n : Name) : Elab.Term.TermElabM Unit := do
  let some i := (← getEnv).find? n | throwError "missing old auxiliary"
  for dep in i.type.getUsedConstants do
    if dep.toString.startsWith "adelicSum._proof_" && !((← getEnv).contains (adelicStableName dep)) then
      captureAdelicProof dep
  unless ← isProp i.type do throwError "non-proposition proof auxiliary: {n}"
  addDecl <| .axiomDecl {name:=adelicStableName n, levelParams:=i.levelParams, type:=adelicStableExpr i.type, isUnsafe:=false}
run_cmd liftTermElabM do
  let ci ← getConstInfo `adelicSum.eq_1
  for dep in ci.type.getUsedConstants do
    if dep.toString.startsWith "adelicSum._proof_" && !((← getEnv).contains (adelicStableName dep)) then captureAdelicProof dep
  addDecl <| .axiomDecl {name:=`OldAdelicEquation,levelParams:=ci.levelParams,type:=adelicStableExpr ci.type,isUnsafe:=false}
'''
else:
 f=target/'CheckAdelicData.lean'
 src='''import OldAdelicData
import Lean
open Lean Meta Elab Command
set_option Elab.async false
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let ci ← getConstInfo `adelicSum.eq_1
  let other ← getConstInfo `OldAdelicEquation
  let us := ci.levelParams.map Level.param
  let t := other.type.instantiateLevelParams other.levelParams us
  let ok ← withTransparency .all <| isDefEq t ci.type
  logInfo m!"Original generated equation type definitionally equal after isolated original private proof naming: {ok}"
  addDecl <| .thmDecl {name:=`OriginalAdelicEquationVerified,levelParams:=ci.levelParams,type:=t,value:=mkConst ci.name us}
'''
f.write_text(src)
cmd=['/opt/lean/toolchains/lean-4.33.0-linux/bin/lean','-j1','--root='+str(target)]
if a=='old':cmd+=['-o',str(f.with_suffix('.olean'))]
res=sp.run(['taskset','-c','8',*cmd,str(f)],cwd=target,env=env);raise SystemExit(res.returncode)
