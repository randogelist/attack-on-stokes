import AttackOnTPC.ShiftedHausdorffCore
import AttackOnTPC.FixedAnchorInterface
import LanglandsAssembly.UniversalGrandRHBridge

set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open scoped Topology
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff

namespace AttackOnTPC.UniversalShiftedEdge

/-! A literal universal-family-to-principal-zeta receiving bridge.
Coverage is required because the project UniversalCompletedLFamily is
abstract. The analytic principal-strip-RH to Abel limit and shifted
edge inputs are not asserted as proved. The actual readout is the
chosen limit of the previously defined critical-anchor Abel integral,
not an arbitrary free sequence. -/

structure PrincipalCoverage (U : UniversalCompletedLFamily) where
  object : U.Object
  zero_preserving : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
    riemannZeta ρ = 0 → U.nontrivialZero object ρ

def PrincipalStripRH : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
    riemannZeta ρ = 0 → ρ.re = (1 : ℝ) / 2

theorem universal_to_principal (U : UniversalCompletedLFamily)
    (C : PrincipalCoverage U) (h : UNIVERSAL_RH_PLUS U) :
    PrincipalStripRH := by
  intro ρ h0 h1 hz
  exact h C.object ρ (C.zero_preserving ρ h0 h1 hz)

abbrev principal : DirichletCharacter ℂ 1 := 1

def actualReadout (n : ℕ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (normalizedReadout principal (criticalAnchor principal) n)

def PrincipalAnchorCutoff : Prop :=
  ∀ t : ℝ, Tendsto (fun M : ℕ => zeroStatistic principal (anchorTest M t))
    atTop (𝓝 (criticalAnchor principal t))

def PrincipalAbelLimit : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Tendsto (normalizedReadout principal (criticalAnchor principal) n)
      (𝓝[>] 0) (𝓝 (QuarterGap.ratio n))

theorem actualReadout_exact (h : PrincipalAbelLimit) :
    ExactRatioReadout actualReadout := by
  intro n hn
  letI : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  unfold actualReadout
  exact (h n hn).limUnder_eq

def arithmeticAnchor (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hC : PrincipalAnchorCutoff) : OrderedAnchor principal where
  inner t M := zeroStatistic principal (anchorTest M t)
  value := criticalAnchor principal
  inner_limit t M := hAHVR 1 principal
    DirichletCharacter.isPrimitive_one_level_one (anchorTest M t)
  outer_limit := hC

/-- Two remaining types of provider: the actual spectral reconstruction
and the shifted edge. The first is a classical-on-paper RH route;
the latter is TPC-equivalent once the readout is exact. -/
structure PrincipalProviders : Prop where
  cutoff : PrincipalAnchorCutoff
  abel_of_RH : PrincipalStripRH → PrincipalAbelLimit
  edge_of_RH : PrincipalStripRH → EdgeSaturation actualReadout

def UniversalEdgeConclusions : Prop :=
  ∃ A : OrderedAnchor principal,
    A.value = criticalAnchor principal ∧
    ExactRatioReadout actualReadout ∧
    IsProbabilityMeasure (shiftedMeasure actualReadout) ∧
    EdgeSaturation actualReadout ∧
    HXY.HXYClosure actualReadout ∧
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture

theorem UNIVERSAL_RH_HVR_SHIFTED_EDGE_SATURATION
    (U : UniversalCompletedLFamily) (C : PrincipalCoverage U)
    (hURH : UNIVERSAL_RH_PLUS U) (hAHVR : AHVRPNT_UNCONDITIONAL)
    (P : PrincipalProviders) : UniversalEdgeConclusions := by
  have hRH := universal_to_principal U C hURH
  have hA := actualReadout_exact (P.abel_of_RH hRH)
  have hE := P.edge_of_RH hRH
  have ht := SHIFTED_EDGE_GP_GGH_HXY_TPC actualReadout hA hE
  exact ⟨arithmeticAnchor hAHVR P.cutoff, rfl, hA,
    shiftedMeasure_probability actualReadout hA, hE, ht⟩

theorem UNIVERSAL_EDGE_TO_TPC (h : UniversalEdgeConclusions) :
    TwinPrimeConjecture := by
  obtain ⟨_, _, _, _, _, _, _, _, ht⟩ := h
  exact ht

end AttackOnTPC.UniversalShiftedEdge
