import RHRed.Compare

namespace RHRed
open Lean

/-- Compare the arithmetic hypothesis with its proof and with the closed
    route. Charge a dependency only once, including dependencies in types.
    Severing an edge below is a size diagnostic only. -/
def measureTwists (base test supply closed : Name) : CoreM Unit := do
  let env ← getEnv
  let baseline ← scan env base (← restoredGraph env)
  let fit := `exists_isFitFamily
  -- Each cut is independent, so overlapping counts must never be added.
  for n in #[fit, `denominatorLe_rowBudget, `ribet_columns, `sum_blockLoss_le,
      `block_defect_le_at_place, `exists_mFoldTwist_selmerLengthLe, `exists_length_shaOdd_le] do
    unless baseline.order.contains n do throwError "Missing {n} in {base}"
    let cut ← scan env base (baseline.graph.insert n ⟨0, #[]⟩)
    logInfo m!"RHRed {base} exclusive to {n} including its statement, {baseline.nodes - cut.nodes} nodes"
  let interfaceRoot := `RHRed.Twist.fromLifts
  checkAxioms interfaceRoot
  let interfaceProof ← scan env interfaceRoot baseline.graph
  for n in #[fit, `Data.heightLe_volume_ratio_sq, `Data.heightLe_volume_rows,
      `denominatorLe_rowBudget, `exists_mFoldTwist_selmerLengthLe] do
    if interfaceProof.order.contains n then throwError "Lift comparison reuses {n}"
  reportSize s!"conditional {interfaceRoot}" interfaceProof
  let mut graph := interfaceProof.graph
  for t in [test, supply, closed] do
    checkAxioms t
    let r ← scan env t graph
    graph := r.graph
    for n in r.order do
      if #[base, `RHInterchange.directRH, `riemannHypothesis, `New.grh, `RHRed.combinedRH,
           `RHRed.reducedRH, `Data.integral_forms_long, `Data.heightLe_volume_ratio_sq,
           `RHNative.CompactPrimeError.star_inequality,
           `RHNative.CompactPrimeError.eventually_primeError_le_rpow].contains n then
        throwError "Unexpected dependency {n} of {t}"
      if t == test && #[fit, `denominatorLe_rowBudget, `exists_mFoldTwist_selmerLengthLe,
          `Data.heightLe_volume_rows].contains n then
        throwError "Twist dependency {n} in conditional theorem {t}"
    unless r.order.contains `Data.exists_family_covolumeSq_le do throwError "Missing rows in {t}"
    if t == test then
      reportSize s!"conditional {t}" r
    else
      unless r.order.contains fit && r.order.contains interfaceRoot do
        throwError "Expected the lift comparison and original twist supply in {t}"
      reportSize s!"closed {t}" r
    if t == closed then
      let some (.thmInfo th) := env.find? t | throwError "Missing {t}"
      unless th.type.isConstOf `RiemannHypothesis && r.order.contains test &&
          r.order.contains supply do throwError "Expected both steps of the proof"

end RHRed
