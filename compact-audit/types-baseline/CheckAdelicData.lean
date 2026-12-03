import OldAdelicData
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
