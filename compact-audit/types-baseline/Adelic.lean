import CompactOriginalTypes
import Lean
open Lean Meta Elab Command
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env ← getEnv
  let comp ← getConstInfo `adelicSum.eq_1
  let snap ← getConstInfo (Name.str `CompactTypeSnapshot "adelicSum.eq_1")
  let c := comp.type
  let t := snap.type.instantiateLevelParams snap.levelParams (comp.levelParams.map Level.param)
  let d ← IO.FS.Handle.mk "/var/tmp/ahvr-tree-compact-reduction/types-baseline/adelic-comparison" .write
  d.putStrLn (← ppExpr c).pretty
  d.putStrLn (← ppExpr t).pretty
  let a := c.getUsedConstants
  let b := t.getUsedConstants
  d.putStrLn (toString <| a.filter (fun n => !b.contains n))
  d.putStrLn (toString <| b.filter (fun n => !a.contains n))
  try
    addDecl <| .thmDecl {name:=`oldEqByNew, levelParams:=comp.levelParams,type:=t,value:=mkConst comp.name (comp.levelParams.map Level.param)}
    logInfo "Kernel accepted new equation theorem at exact old type"
  catch ex => logInfo m!"Kernel rejected direct transport: {ex.toMessageData}"
  try
    let pf ← forallTelescope t fun xs goal => do
      let .some (_, lhs,_) := goal.eq? | throwError "expected equation"
      mkLambdaFVars xs (← mkEqRefl lhs)
    addDecl <| .thmDecl {name:=`oldEqByRfl,levelParams:=comp.levelParams,type:=t,value:=pf}
    logInfo "Kernel accepted original defining equation by reflexivity"
  catch ex => logInfo m!"Kernel rejected old rfl: {ex.toMessageData}"
