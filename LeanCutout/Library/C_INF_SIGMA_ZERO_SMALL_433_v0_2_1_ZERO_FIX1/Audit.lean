import C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY
import CInfSmall.ZeroUniqueness
import Lean
import Lean.Util.CollectAxioms

/-!
Fresh external audit. The runner never accepts a cached Audit.olean.
Assembly fills the three marked blocks. The unfilled template fails closed:
its inventory is empty and its root name is anonymous.
-/

set_option autoImplicit false
set_option Elab.async false

open Lean Elab Command
open Set
open scoped ContDiff

namespace CInfSmallAudit

-- BEGIN_ROOT_NAME
private def rootName : Name := ``CInfSmall.C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY_OF_ENDPOINTS
-- END_ROOT_NAME

-- BEGIN_ROOT_EXACT_TYPE
private theorem rootExactType :
    ∀ C3 C6 : ℝ, CInfSmall.AnalyticEndpoints C3 C6 →
      ∀ ν : ℝ, 0 < ν → ∀ u0 : CInfSmall.Field,
        CInfSmall.SmallDatum ν C3 u0 → CInfSmall.GlobalConclusion ν u0 :=
  @CInfSmall.C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY_OF_ENDPOINTS
-- END_ROOT_EXACT_TYPE

/- Exact smooth-order guards. Bare outer top would fail these witnesses. -/
private theorem smoothFieldScope (f : CInfSmall.Field) :
    CInfSmall.SmoothField f ↔ ContDiff ℝ ∞ (CInfSmall.liftField f) := Iff.rfl

private theorem smoothScalarScope (f : CInfSmall.ScalarField) :
    CInfSmall.SmoothScalar f ↔ ContDiff ℝ ∞ (CInfSmall.liftScalar f) := Iff.rfl

private theorem smoothTestScope (u : CInfSmall.Velocity) :
    CInfSmall.SmoothTest u ↔
      ContDiff ℝ ∞ (fun z : ℝ × CInfSmall.Vec =>
        u z.1 (CInfSmall.quotientPoint z.2)) := Iff.rfl

private theorem classicalVelocityScope (ν T : ℝ) (u0 : CInfSmall.Field)
    (u : CInfSmall.Velocity) (p : CInfSmall.Pressure)
    (h : CInfSmall.ClassicalOn ν u0 u p T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × CInfSmall.Vec =>
      u z.1 (CInfSmall.quotientPoint z.2))
      ((Ico 0 T) ×ˢ (univ : Set CInfSmall.Vec)) := h.2.1

private theorem classicalPressureScope (ν T : ℝ) (u0 : CInfSmall.Field)
    (u : CInfSmall.Velocity) (p : CInfSmall.Pressure)
    (h : CInfSmall.ClassicalOn ν u0 u p T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × CInfSmall.Vec =>
      p z.1 (CInfSmall.quotientPoint z.2))
      ((Ico 0 T) ×ˢ (univ : Set CInfSmall.Vec)) := h.2.2.1

private theorem zeroRootExactType :
    ∀ {ν : ℝ}, 0 < ν → CInfSmall.GlobalConclusion ν (0 : CInfSmall.Field) :=
  @CInfSmall.ZeroMilestone.ZERO_DATUM_GLOBAL_REGULARITY

private theorem zeroSmallExactType :
    ∀ {ν C3 : ℝ}, 0 < ν → 0 < C3 →
      ∃ u0 : CInfSmall.Field, u0 = 0 ∧
        CInfSmall.SmallDatum ν C3 u0 ∧ CInfSmall.GlobalConclusion ν u0 :=
  @CInfSmall.ZeroMilestone.ZERO_SMALL_DATUM_CALIBRATION


-- BEGIN_THEOREM_INVENTORY
private def theoremInventory : Array Name := #[
  ``H12FourierFoundations.modeReal_zero,
  ``H12FourierFoundations.modeReal_add,
  ``H12FourierFoundations.modeReal_neg,
  ``H12FourierFoundations.freq_nonneg,
  ``H12FourierFoundations.freq_zero,
  ``H12FourierFoundations.freq_neg,
  ``H12FourierFoundations.freq_add_le,
  ``H12FourierFoundations.leray_solenoidal,
  ``H12FourierFoundations.leray_norm_le,
  ``H12FourierFoundations.hhalfTerm_nonneg,
  ``H12FourierFoundations.hthreeHalfTerm_nonneg,
  ``H12FourierFoundations.heatFactor_pos,
  ``H12FourierFoundations.heatFactor_le_one,
  ``H12FourierFoundations.heatCoeff_zero_time,
  ``H12FourierFoundations.heatCoeff_solenoidal,
  ``H12FourierFoundations.hhalfTerm_heat_le,
  ``H12FourierFoundations.heatDatum_coeff,
  ``H12FourierFoundations.rawTransport_zero_left,
  ``H12FourierFoundations.rawTransport_zero_right,
  ``H12FourierFoundations.projectedTransport_solenoidal,
  ``H12FourierFoundations.projectedTransport_norm_le,
  ``H12FourierFoundations.torus_fourier_add,
  ``H12FourierFoundations.H12_FOURIER_FOUNDATIONS,
  ``H12SpectralEnergyBridge.honeTerm_nonneg,
  ``H12SpectralEnergyBridge.honeTerm_sq_eq_hhalf_mul_hthreeHalf,
  ``H12SpectralEnergyBridge.finite_critical_interpolation,
  ``H12SpectralEnergyBridge.hhalfSq_nonneg,
  ``H12SpectralEnergyBridge.heat_hhalfSq_le,
  ``H12SpectralEnergyBridge.torus_character_product,
  ``H12SpectralEnergyBridge.H12_SPECTRAL_ENERGY_BRIDGE,
  ``H12CriticalAbsorption.criticalRadius_pos,
  ``H12CriticalAbsorption.initialRadius_pos,
  ``H12CriticalAbsorption.initialRadius_lt_criticalRadius,
  ``H12CriticalAbsorption.initialSmall_implies_bootstrapSmall,
  ``H12CriticalAbsorption.critical_nonlinearity_absorbed,
  ``H12CriticalAbsorption.absorbed_energy_inequality,
  ``H12CriticalAbsorption.energy_term_nonpositive,
  ``H12CriticalAbsorption.H12_CRITICAL_ABSORPTION,
  ``H12CriticalTrilinearCompiler.criticalConstant_pos,
  ``H12CriticalTrilinearCompiler.critical_trilinear,
  ``H12CriticalTrilinearCompiler.critical_trilinear_absorbed,
  ``H12CriticalTrilinearCompiler.critical_energy_absorbed,
  ``H12CriticalTrilinearCompiler.critical_energy_term_nonpositive,
  ``H12CriticalTrilinearCompiler.H12_CRITICAL_TRILINEAR_COMPILER,
  ``H12HolderLpAdapter.real_holder_33,
  ``H12HolderLpAdapter.real_holder_32_3,
  ``H12HolderLpAdapter.pFinal_eq_one,
  ``H12HolderLpAdapter.tripleProduct_norm_le,
  ``H12HolderLpAdapter.criticalHolder_of_realization,
  ``H12HolderLpAdapter.critical_trilinear_of_realization,
  ``H12HolderLpAdapter.critical_trilinear_absorbed_of_realization,
  ``H12HolderLpAdapter.H12_HOLDER_LP_ADAPTER,
  ``NSEPointwisePairingIdentification.advection_norm_le,
  ``NSEPointwisePairingIdentification.abs_pointwisePairing_le,
  ``NSEPointwisePairingIdentification.abs_pointwisePairing_ae,
  ``NSEPointwisePairingIdentification.integral_pairing_dominated,
  ``NSEPointwisePairingIdentification.criticalHolder_of_nsePairing,
  ``NSEPointwisePairingIdentification.critical_trilinear_of_nsePairing,
  ``NSEPointwisePairingIdentification.critical_trilinear_absorbed_of_nsePairing,
  ``NSEPointwisePairingIdentification.NSE_POINTWISE_PAIRING_IDENTIFICATION,
  ``NSEPairingPointwiseLpLift.tripleProduct_norm_ae,
  ``NSEPairingPointwiseLpLift.pointwiseLift_of_ae,
  ``NSEPairingPointwiseLpLift.physical_pointwise_bound,
  ``NSEPairingPointwiseLpLift.criticalHolder_of_physicalLpData,
  ``NSEPairingPointwiseLpLift.critical_trilinear_of_physicalLpData,
  ``NSEPairingPointwiseLpLift.critical_trilinear_absorbed_of_physicalLpData,
  ``NSEPairingPointwiseLpLift.NSE_PAIRING_POINTWISE_LP_LIFT,
  ``NSEPhysicalLpDataConstruction.tripleMagnitude_memLp_one,
  ``NSEPhysicalLpDataConstruction.pairing_norm_ae_le,
  ``NSEPhysicalLpDataConstruction.pairing_memLp_one,
  ``NSEPhysicalLpDataConstruction.velocityLp_ae,
  ``NSEPhysicalLpDataConstruction.jacobianLp_ae,
  ``NSEPhysicalLpDataConstruction.testLp_ae,
  ``NSEPhysicalLpDataConstruction.pairingLp_ae,
  ``NSEPhysicalLpDataConstruction.criticalHolder_of_rawPhysicalFields,
  ``NSEPhysicalLpDataConstruction.critical_trilinear_of_rawPhysicalFields,
  ``NSEPhysicalLpDataConstruction.critical_trilinear_absorbed_of_rawPhysicalFields,
  ``NSEPhysicalLpDataConstruction.NSE_PHYSICAL_LP_DATA_CONSTRUCTION,
  ``PeriodicStrongSliceToRawPhysicalFields.advection_aestronglyMeasurable,
  ``PeriodicStrongSliceToRawPhysicalFields.pairing_aestronglyMeasurable,
  ``PeriodicStrongSliceToRawPhysicalFields.periodicStrongSlice_has_rawPhysicalFields,
  ``PeriodicStrongSliceToRawPhysicalFields.criticalHolder_of_periodicStrongSlice,
  ``PeriodicStrongSliceToRawPhysicalFields.critical_trilinear_of_periodicStrongSlice,
  ``PeriodicStrongSliceToRawPhysicalFields.critical_trilinear_absorbed_of_periodicStrongSlice,
  ``PeriodicStrongSliceToRawPhysicalFields.PERIODIC_STRONG_SLICE_TO_RAW_PHYSICAL_FIELDS,
  ``PeriodicHhalfL3ComponentCompiler.sum3_le_of_forall_le,
  ``PeriodicHhalfL3ComponentCompiler.sum9_le_of_forall_le,
  ``PeriodicHhalfL3ComponentCompiler.compiledConstant_pos,
  ``PeriodicHhalfL3ComponentCompiler.velocity_compiled,
  ``PeriodicHhalfL3ComponentCompiler.gradient_compiled,
  ``PeriodicHhalfL3ComponentCompiler.lambda_compiled,
  ``PeriodicHhalfL3ComponentCompiler.critical_trilinear_of_scalarEndpoint,
  ``PeriodicHhalfL3ComponentCompiler.critical_trilinear_absorbed_of_scalarEndpoint,
  ``PeriodicHhalfL3ComponentCompiler.PERIODIC_HHALF_L3_COMPONENT_COMPILER,
  ``CInfSmall.global_evolution_of_infinite_horizon,
  ``CInfSmall.physical_critical_energy_bound,
  ``CInfSmall.flow_first_exit_integrated,
  ``CInfSmall.flow_serrin46_bound,
  ``CInfSmall.flow_finite_serrin_control,
  ``CInfSmall.hNorm_nonneg,
  ``CInfSmall.criticalNorm_nonneg,
  ``CInfSmall.dissipationNorm_nonneg,
  ``CInfSmall.MaximalFlow.active_of_mem_Icc,
  ``CInfSmall.MaximalFlow.E_nonneg,
  ``CInfSmall.MaximalFlow.D_nonneg,
  ``CInfSmall.TimeCalculus.first_exit_invariant,
  ``CInfSmall.TimeCalculus.prefix_integrated_dissipation,
  ``CInfSmall.TimeCalculus.critical_first_exit_integrated,
  ``CInfSmall.TimeCalculus.serrin_budget_of_dissipation,
  ``CInfSmall.TimeCalculus.dissipation_to_serrin46,
  ``CInfSmall.C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY_OF_ENDPOINTS,
  ``CInfSmall.frozen_root_of_analytic_endpoints,
  ``CInfSmall.ZeroMilestone.kineticEnergy_nonneg,
  ``CInfSmall.ZeroMilestone.gradientEnergy_nonneg,
  ``CInfSmall.ZeroMilestone.kineticEnergy_zero,
  ``CInfSmall.ZeroMilestone.ae_zero_of_kineticEnergy_zero,
  ``CInfSmall.ZeroMilestone.lerayHopf_zero_every_time,
  ``CInfSmall.ZeroMilestone.zero_lhUnique,
  ``CInfSmall.ZeroMilestone.fourierCoeff_zero,
  ``CInfSmall.ZeroMilestone.sobolevTerm_zero,
  ``CInfSmall.ZeroMilestone.hNorm_zero,
  ``CInfSmall.ZeroMilestone.criticalNorm_zero,
  ``CInfSmall.ZeroMilestone.zero_hasSobolevNorm,
  ``CInfSmall.ZeroMilestone.zero_smoothDatum,
  ``CInfSmall.ZeroMilestone.zero_smallDatum,
  ``CInfSmall.ZeroMilestone.zero_nseAt,
  ``CInfSmall.ZeroMilestone.zero_classicalOn,
  ``CInfSmall.ZeroMilestone.zero_globalEvolution,
  ``CInfSmall.ZeroMilestone.zero_strongSobolevTrace,
  ``CInfSmall.ZeroMilestone.ZERO_DATUM_GLOBAL_REGULARITY,
  ``CInfSmall.ZeroMilestone.ZERO_CLASS_NONEMPTY,
  ``CInfSmall.ZeroMilestone.ZERO_SMALL_DATUM_CALIBRATION
]
-- END_THEOREM_INVENTORY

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
      throwError "Root type differs from frozen conditional signature.\nActual: {actual.type}\nExpected: {expected.type}"


private def auditAdditionalExactType (actualName witnessName : Name) : CommandElabM Unit := do
  auditTheorem witnessName
  let env ← getEnv
  let some actual := env.checked.get.find? actualName
    | throwError "Missing checked additional root: {actualName}"
  let some expected := env.checked.get.find? witnessName
    | throwError "Missing checked additional type witness: {witnessName}"
  liftTermElabM do
    unless ← Meta.isDefEq actual.type expected.type do
      throwError "Additional root type mismatch: {actualName}"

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
  auditAdditionalExactType ``CInfSmall.ZeroMilestone.ZERO_DATUM_GLOBAL_REGULARITY ``zeroRootExactType
  auditAdditionalExactType ``CInfSmall.ZeroMilestone.ZERO_SMALL_DATUM_CALIBRATION ``zeroSmallExactType
  for n in #[``smoothFieldScope, ``smoothScalarScope, ``smoothTestScope,
      ``classicalVelocityScope, ``classicalPressureScope] do
    auditTheorem n
  for n in theoremInventory do
    auditTheorem n
    liftIO <| IO.println s!"AUDIT_THEOREM={n}"
  liftIO <| IO.println "SMOOTH_SCOPE=PASS_C_INFINITY"
  liftIO <| IO.println "ZERO_ROOT_EXACT_TYPE=PASS"
  liftIO <| IO.println "ZERO_SMALL_CLASS_EXACT_TYPE=PASS"
  liftIO <| IO.println "ROOT_EXACT_TYPE=PASS"
  liftIO <| IO.println "C_INF_SIGMA_ZERO_SMALL::AUDIT=PASS_STANDARD_ONLY"

end CInfSmallAudit
