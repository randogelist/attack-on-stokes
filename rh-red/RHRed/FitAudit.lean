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
  unless baseline.order.contains fit do throwError "No simultaneous twist construction"
  let cut ← scan env base (baseline.graph.insert fit ⟨0, #[]⟩)
  logInfo m!"RHRed {base} exclusive to {fit} including its statement, {baseline.nodes - cut.nodes} nodes"
  let mut graph := baseline.graph
  for t in [test, supply, closed] do
    checkAxioms t
    let r ← scan env t graph
    graph := r.graph
    for n in r.order do
      if #[base, `RHInterchange.directRH, `riemannHypothesis, `New.grh, `RHRed.combinedRH,
           `RHRed.reducedRH, `Data.integral_forms_long, `RHNative.CompactPrimeError.star_inequality,
           `RHNative.CompactPrimeError.eventually_primeError_le_rpow].contains n then
        throwError "Unexpected dependency {n} of {t}"
      if t == test && #[fit, `denominatorLe_rowBudget, `exists_mFoldTwist_selmerLengthLe,
          `Data.heightLe_volume_ratio_sq, `Data.heightLe_volume_rows].contains n then
        throwError "Twist dependency {n} in conditional theorem {t}"
    unless r.order.contains `Data.exists_family_covolumeSq_le do throwError "Missing rows in {t}"
    if t == test then
      reportSize s!"conditional {t}" r
    else
      unless r.order.contains fit do throwError "Expected the original twist supply in {t}"
      reportSize s!"closed {t}" r
    if t == closed then
      let some (.thmInfo th) := env.find? t | throwError "Missing {t}"
      unless th.type.isConstOf `RiemannHypothesis && r.order.contains test &&
          r.order.contains supply do throwError "Expected both steps of the proof"

end RHRed
