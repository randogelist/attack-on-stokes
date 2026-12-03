import Main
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
