import C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN
import Lean
import Lean.Util.CollectAxioms

/-!
Fresh theorem-level external audit. No cached Audit.olean is accepted.
The path root retains the exact analytic slab-data argument. The budget,
previous class criterion, and C-infinity convention are restated separately.
-/

set_option autoImplicit false
set_option Elab.async false

open Lean Elab Command MeasureTheory Set
open CInfSigmaZeroSmall CInfSigmaZeroSmallEnergy
open scoped BigOperators ContDiff ENNReal

namespace CInfSigmaZeroSmallEnergyAudit

private def rootName : Name :=
  ``CInfSigmaZeroSmallEnergy.C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN

private theorem rootExactType :
    ∀ (ν C3 C6 T : ℝ), 0 < C3 → 0 ≤ T →
      ∀ (u0 : CInfSigmaZeroSmall.Field), u0 ∈ CInfSigmaZeroSmall.K ν C3 →
        ∀ (u : CInfSigmaZeroSmallEnergy.Path), u 0 = u0 →
          CInfSigmaZeroSmallEnergy.CriticalSlabData ν C3 C6 T u → CInfSigmaZeroSmallEnergy.EnergySerrinBudget ν C3 C6 T u0 u :=
  @CInfSigmaZeroSmallEnergy.C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN

private theorem classExactType :
    ∀ (ν C3 : ℝ), 0 < C3 → ∀ f : CInfSigmaZeroSmall.Field,
      f ∈ CInfSigmaZeroSmall.K ν C3 ↔
        CInfSigmaZeroSmall.SmoothDatum f ∧ Summable (CInfSigmaZeroSmall.criticalDensity f) ∧
          8 * C3 ^ 3 * Real.sqrt (∑' k : CInfSigmaZeroSmall.Frequency, CInfSigmaZeroSmall.criticalDensity f k) < ν :=
  @CInfSigmaZeroSmall.C_INF_SIGMA_ZERO_SMALL_CLASS_EXACT

private theorem smoothExactType (f : CInfSigmaZeroSmall.Field) :
    CInfSigmaZeroSmall.SmoothField f ↔ ContDiff ℝ ∞ (CInfSigmaZeroSmall.liftField f) := Iff.rfl

private theorem budgetExactType (ν C3 C6 T : ℝ) (u0 : CInfSigmaZeroSmall.Field) (u : CInfSigmaZeroSmallEnergy.Path) :
    CInfSigmaZeroSmallEnergy.EnergySerrinBudget ν C3 C6 T u0 u ↔
      7 * ν / 8 < ν - C3 ^ 3 * CInfSigmaZeroSmall.criticalNorm u0 ∧
      (∀ t ∈ Icc 0 T,
        CInfSigmaZeroSmall.criticalNorm (u t) ≤ CInfSigmaZeroSmall.criticalNorm u0 ∧
        CInfSigmaZeroSmall.criticalNorm (u t) ^ 2 + 2 * (ν - C3 ^ 3 * CInfSigmaZeroSmall.criticalNorm u0) *
          (∫ s in (0 : ℝ)..t, CInfSigmaZeroSmallEnergy.dissipationNorm (u s) ^ 2) ≤ CInfSigmaZeroSmall.criticalNorm u0 ^ 2 ∧
        CInfSigmaZeroSmall.criticalNorm (u t) ^ 4 + 4 * (ν - C3 ^ 3 * CInfSigmaZeroSmall.criticalNorm u0) *
          (∫ s in (0 : ℝ)..t,
            CInfSigmaZeroSmall.criticalNorm (u s) ^ 2 * CInfSigmaZeroSmallEnergy.dissipationNorm (u s) ^ 2) ≤ CInfSigmaZeroSmall.criticalNorm u0 ^ 4) ∧
      (CInfSigmaZeroSmallEnergy.SpacetimeMeasurable u T ∧
        (∀ t ∈ Icc 0 T, MemLp (u t) 6 CInfSigmaZeroSmall.torusMeasure) ∧
        IntervalIntegrable (fun t => CInfSigmaZeroSmallEnergy.serrinDensity (u t)) volume 0 T) ∧
      (∫ t in (0 : ℝ)..T, CInfSigmaZeroSmallEnergy.serrinDensity (u t)) ≤
        C6 ^ 4 * CInfSigmaZeroSmall.criticalNorm u0 ^ 4 / (4 * (ν - C3 ^ 3 * CInfSigmaZeroSmall.criticalNorm u0)) :=
  Iff.rfl

private def theoremInventory : Array Name := #[
  ``CInfSigmaZeroSmall.frequency_nonneg,
  ``CInfSigmaZeroSmall.criticalDensity_nonneg,
  ``CInfSigmaZeroSmall.criticalNorm_nonneg,
  ``CInfSigmaZeroSmall.criticalMass_toReal,
  ``CInfSigmaZeroSmall.criticalNorm_eq_sqrt_tsum,
  ``CInfSigmaZeroSmall.criticalMass_ne_top_of_finite,
  ``CInfSigmaZeroSmall.summable_criticalDensity_of_finite,
  ``CInfSigmaZeroSmall.finite_of_summable_criticalDensity,
  ``CInfSigmaZeroSmall.finiteCriticalNorm_iff_summable,
  ``CInfSigmaZeroSmall.mem_K_iff,
  ``CInfSigmaZeroSmall.C_INF_SIGMA_ZERO_SMALL_CLASS_EXACT,
  ``CInfSigmaZeroSmall.smooth_of_mem_K,
  ``CInfSigmaZeroSmall.finite_of_mem_K,
  ``CInfSigmaZeroSmall.summable_of_mem_K,
  ``CInfSigmaZeroSmall.criticalNorm_lt_of_mem_K,
  ``CInfSigmaZeroSmall.smallness_of_mem_K,
  ``CInfSigmaZeroSmall.viscosity_pos_of_mem_K,
  ``CInfSigmaZeroSmall.coercivity_of_mem_K,
  ``CInfSigmaZeroSmall.K_mono_viscosity,
  ``CInfSigmaZeroSmall.fourierCoeff_zero,
  ``CInfSigmaZeroSmall.criticalDensity_zero,
  ``CInfSigmaZeroSmall.criticalMass_zero,
  ``CInfSigmaZeroSmall.criticalSize_zero,
  ``CInfSigmaZeroSmall.criticalNorm_zero,
  ``CInfSigmaZeroSmall.smoothDatum_zero,
  ``CInfSigmaZeroSmall.zero_mem_K,
  ``CInfSigmaZeroSmall.K_nonempty,
  ``CInfSigmaZeroSmall.datum_nonempty,
  ``CInfSmallTimeEnergy.first_exit_invariant,
  ``CInfSmallTimeEnergy.integrated_dissipation,
  ``CInfSmallTimeEnergy.bootstrap_absorption,
  ``CInfSmallTimeEnergy.critical_nonincrease,
  ``CInfSmallTimeEnergy.gap_strict,
  ``CInfSmallTimeEnergy.gap_absorption,
  ``CInfSmallTimeEnergy.hasDerivAt_fourth_of_square,
  ``CInfSmallTimeEnergy.integrated_quartic,
  ``CInfSmallTimeEnergy.critical_energy_quartic,
  ``CInfSmallTimeEnergy.serrin_budget_from_quartic,
  ``CInfSigmaZeroSmallEnergy.dissipationNorm_nonneg,
  ``CInfSigmaZeroSmallEnergy.serrinDensity_nonneg,
  ``CInfSigmaZeroSmallEnergy.serrin_density_integrable,
  ``CInfSigmaZeroSmallEnergy.serrin46_of_slab_data,
  ``CInfSigmaZeroSmallEnergy.initialGap_pos,
  ``CInfSigmaZeroSmallEnergy.C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN
]

private def standardAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/-- Check the completed kernel declaration, then its transitive axioms. -/
private def auditTheorem (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  match env.checked.get.find? n with
  | some (.thmInfo info) =>
      let axs ← Lean.collectAxioms n
      for ax in axs do
        unless standardAxioms.contains ax do
          throwError "Forbidden axiom {ax} reachable from {n}"
      logInfo m!"AUDIT_TYPE {n} : {info.type}"
      liftIO <| IO.println s!"AUDIT_AXIOMS={n}|{axs}"
  | some _ =>
      throwError "Required theorem has a different declaration kind: {n}"
  | none =>
      throwError "Required theorem is absent from the checked environment: {n}"

/-- Compare the actual root type with an independently written signature. -/
private def auditRootType : CommandElabM Unit := do
  auditTheorem ``rootExactType
  let env ← getEnv
  let some actual := env.checked.get.find? rootName
    | throwError "Missing checked root: {rootName}"
  let some expected := env.checked.get.find? ``rootExactType
    | throwError "Missing checked exact-type witness"
  liftTermElabM do
    unless ← Meta.isDefEq actual.type expected.type do
      throwError "Root type differs from frozen analytic-slab path signature.\nActual: {actual.type}\nExpected: {expected.type}"

run_cmd do
  if theoremInventory.isEmpty then
    throwError "Audit theorem inventory must be nonempty"
  unless theoremInventory.contains rootName do
    throwError "Root is absent from the required theorem inventory"
  let mut seen : NameSet := {}
  for n in theoremInventory do
    if seen.contains n then
      throwError "Duplicate theorem in audit inventory: {n}"
    seen := seen.insert n
  -- Completion and exact signature are checked before any success receipt.
  auditRootType
  auditTheorem ``classExactType
  auditTheorem ``smoothExactType
  auditTheorem ``budgetExactType
  for n in theoremInventory do
    auditTheorem n
    liftIO <| IO.println s!"AUDIT_THEOREM={n}"
  liftIO <| IO.println "ROOT_EXACT_TYPE=PASS"
  liftIO <| IO.println "C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN::AUDIT=PASS_STANDARD_ONLY"

end CInfSigmaZeroSmallEnergyAudit
