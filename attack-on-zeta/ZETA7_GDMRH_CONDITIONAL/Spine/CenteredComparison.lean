import ZETA7_GDMRH_CONDITIONAL.Spine.GaussDirection
import LanglandsAssembly.AHVRPNTSharpCutoffClosure

/-!
Literal directional zero-resolvent and centered-correction receiver.
The comparison hypothesis below is an OPEN theorem obligation, not
a new admitted research axiom. In particular it must ultimately be
derived from the selected exact RH/AHVR/AHVRPNT assumptions and the
classical centered logarithmic-derivative identity.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open AttackOnZetaSeriousCandidateKGRH
open scoped BigOperators Topology

namespace Zeta7GDMRH

open LanglandsAssembly.AHVRPNTSharpCutoff

/-- Character at level L*q, obtained by induction of each constituent
character and multiplication. Primitive induction is applied separately. -/
def kingsJoinedCharacter {L q : ℕ} (η : DirichletCharacter ℂ L)
    (ψ : DirichletCharacter ℂ q) : DirichletCharacter ℂ (L * q) :=
  DirichletCharacter.changeLevel (show L ∣ L * q from ⟨q, rfl⟩) η *
    DirichletCharacter.changeLevel (show q ∣ L * q from ⟨L, Nat.mul_comm L q⟩) ψ

/-- Multiplicity-weighted centered resolvent summand of the actual
primitive completed L-function, anchored at 2. Under the selected
zero-location assumption this indexes its nontrivial zero divisor. -/
def centeredPrimitiveZeroTerm {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (s : ℂ) (t : ℝ) : ℂ := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact (LanglandsAssembly.AHVRPNTSharpCutoff.multiplicity χ.primitiveCharacter t : ℂ) *
    ((s - LanglandsAssembly.AHVRPNTSharpCutoff.criticalPoint t)⁻¹ - ((2 : ℂ) - LanglandsAssembly.AHVRPNTSharpCutoff.criticalPoint t)⁻¹)

def KINGSApproximantsSeven.zeroTerm {L : ℕ} (A : KINGSApproximantsSeven L)
    (hL : 2 ≤ L) (j : ℕ) (η : DirichletCharacter ℂ L)
    (ψ : DirichletCharacter ℂ (A.q j)) (s : ℂ) (t : ℝ) : ℂ := by
  letI : NeZero (L * A.q j) := ⟨Nat.mul_ne_zero (by omega) (A.prime j).ne_zero⟩
  exact centeredPrimitiveZeroTerm (kingsJoinedCharacter η ψ) s t

def KINGSApproximantsSeven.directionalResolvent {L : ℕ}
    (A : KINGSApproximantsSeven L) (hL : 2 ≤ L) (j : ℕ) (s : ℂ) : ℂ := by
  letI : NeZero (A.q j) := ⟨(A.prime j).ne_zero⟩
  exact ∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ (A.q j),
    kingsGaussCoefficient (A.numerator j : ZMod (A.q j)) ψ *
      (∑' t : ℝ, A.zeroTerm hL j η ψ s t)

def kingsRightHalf : Set ℂ := {s | (1 / 2 : ℝ) < s.re}

/-- Proposed exact Lean representation of the selected GDMRH(3,L) slice.
The absolute summability field records well-definedness of the centered
zero sums, not a new independent CX: the standard zero-counting bound
must supply it under the selected RH input. Integrability is explicit
because Lean's Bochner integral of a nonintegrable function is zero.
The precise correspondence with the paper-level GDMRH assumption is
still an upstream verification obligation. -/
structure GDMRHSliceSeven (L : ℕ) where
  modulus_ge_two : 2 ≤ L
  approximants : KINGSApproximantsSeven L
  zeroSummable : ∀ j (η : DirichletCharacter ℂ L)
    (ψ : DirichletCharacter ℂ (approximants.q j)) (s : ℂ),
    s ∈ kingsRightHalf →
    Summable (fun t : ℝ => approximants.zeroTerm modulus_ge_two j η ψ s t)
  localL2 : ∀ U : Set ℂ, IsOpen U → IsCompact (closure U) →
    closure U ⊆ kingsRightHalf →
    ∃ C : ℝ, ∀ j : ℕ,
      IntegrableOn (fun z => ‖approximants.directionalResolvent modulus_ge_two j z‖ ^ 2)
        U volume ∧
      (∫ z in U, ‖approximants.directionalResolvent modulus_ge_two j z‖ ^ 2) ≤ C

def GDMRHSliceSeven.R {L : ℕ} (D : GDMRHSliceSeven L) :
    ℕ → ℂ → ℂ := D.approximants.directionalResolvent D.modulus_ge_two

def GDMRHCofinalSeven : Prop :=
  ∀ J : ℕ, 2 ≤ J → ∃ j : ℕ, J ≤ j ∧ Nonempty (GDMRHSliceSeven j.factorial)

private theorem closedDisk_in_kingsRightHalf :
    closedBall (1 : ℂ) (1 / 4) ⊆ kingsRightHalf := by
  intro z hz
  have hd := mem_closedBall.mp hz
  rw [dist_eq_norm] at hd
  have hr : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
  have hlo := (abs_le.mp (hr.trans hd)).1
  simp only [Complex.sub_re, Complex.one_re] at hlo
  change (1 / 2 : ℝ) < z.re
  linarith

theorem GDMRHSliceSeven.localDiskL2 {L : ℕ} (D : GDMRHSliceSeven L) :
    ∃ C : ℝ, ∀ j : ℕ,
      IntegrableOn (fun z => ‖D.R j z‖ ^ 2) (ball (1 : ℂ) (1 / 4)) volume ∧
      (∫ z in ball (1 : ℂ) (1 / 4), ‖D.R j z‖ ^ 2) ≤ C := by
  have hs : closure (ball (1 : ℂ) (1 / 4)) ⊆ closedBall (1 : ℂ) (1 / 4) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  exact D.localL2 _ isOpen_ball
    ((isCompact_closedBall (1 : ℂ) (1 / 4)).of_isClosed_subset isClosed_closure hs)
    (hs.trans closedDisk_in_kingsRightHalf)

/-- Pure analytic L2 comparison: an already identified, uniformly
bounded correction incurs no new conductor-dependent factor. -/
theorem localDiskL2_comparison (H R : ℕ → ℂ → ℂ) (C B : ℝ) (hB : 0 ≤ B)
    (hH : ∀ j, ContinuousOn (H j) (closedBall (1 : ℂ) (1 / 4)))
    (hR : ∀ j, IntegrableOn (fun z => ‖R j z‖ ^ 2) (ball (1 : ℂ) (1 / 4)) volume)
    (hL2 : ∀ j, (∫ z in ball (1 : ℂ) (1 / 4), ‖R j z‖ ^ 2) ≤ C)
    (hcomp : ∀ j z, z ∈ ball (1 : ℂ) (1 / 4) → ‖H j z + R j z‖ ≤ B) :
    ∃ M : ℝ, ∀ j, (∫ z in ball (1 : ℂ) (1 / 4), ‖H j z‖ ^ 2) ≤ M := by
  let U : Set ℂ := ball (1 : ℂ) (1 / 4)
  let A : ℝ := (volume : Measure ℂ).real U
  refine ⟨2 * C + A * (2 * B ^ 2), ?_⟩
  intro j
  have hh : IntegrableOn (fun z => ‖H j z‖ ^ 2) U volume :=
    (((hH j).norm.pow 2).integrableOn_compact
      (isCompact_closedBall (1 : ℂ) (1 / 4))).mono_set ball_subset_closedBall
  have hr : IntegrableOn (fun z => 2 * ‖R j z‖ ^ 2) U volume :=
    (hR j).const_mul 2
  have hc : IntegrableOn (fun _ : ℂ => (2 * B ^ 2 : ℝ)) U volume :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall (1 : ℂ) (1 / 4))).mono_set ball_subset_closedBall
  have hpoint (z : ℂ) (hz : z ∈ U) :
      ‖H j z‖ ^ 2 ≤ 2 * ‖R j z‖ ^ 2 + 2 * B ^ 2 := by
    have hnorm : ‖H j z‖ ≤ ‖R j z‖ + B := by
      calc
        _ = ‖(H j z + R j z) - R j z‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖H j z + R j z‖ + ‖R j z‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hcomp j z hz]
    have hsq := (sq_le_sq₀ (norm_nonneg (H j z))
      (add_nonneg (norm_nonneg (R j z)) hB)).2 hnorm
    nlinarith [sq_nonneg (‖R j z‖ - B)]
  have he : (∫ z in U, ‖H j z‖ ^ 2) ≤
      ∫ z in U, (2 * ‖R j z‖ ^ 2 + 2 * B ^ 2) :=
    setIntegral_mono_on hh (hr.add hc) measurableSet_ball hpoint
  rw [integral_add hr hc, integral_const_mul, setIntegral_const, smul_eq_mul] at he
  change (∫ z in U, ‖H j z‖ ^ 2) ≤ 2 * (∫ z in U, ‖R j z‖ ^ 2) + A * (2 * B ^ 2) at he
  have hb : (∫ z in U, ‖R j z‖ ^ 2) ≤ C := hL2 j
  exact he.trans (by linarith)

/-- UNPROVED UPSTREAM BRIDGE INTERFACE, not an axiom declaration.
The holomorphic continuation must be the actual rational-prime series
with its exact principal pole removed, and the error against the literal
primitive-zero resolvent must be bounded uniformly in q on the disk.
The correction is to be derived by the characterwise centered identity
and uniform parity, imprimitive, principal, power and q-prime terms. -/
structure GDMRHAnalyticComparisonSeven {L : ℕ} (D : GDMRHSliceSeven L) where
  H : ℕ → ℂ → ℂ
  holomorphic : ∀ j z, z ∈ closedBall (1 : ℂ) (1 / 4) →
    DifferentiableAt ℂ (H j) z
  exactAgreement : ∀ j (σ : ℝ), 1 < σ →
    H j (σ : ℂ) =
      rationalPhasePrimeSeries 3 L (D.approximants.phase j) σ -
        D.approximants.residue j / ((σ : ℂ) - 1)
  correctionBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ j z, z ∈ ball (1 : ℂ) (1 / 4) →
    ‖H j z + D.R j z‖ ≤ B

theorem centeredPrimeDiskSlice_of_gdmrhComparison {L : ℕ}
    (D : GDMRHSliceSeven L) (P : GDMRHAnalyticComparisonSeven D) :
    Nonempty (CenteredPrimeDiskSlice 3 L) := by
  obtain ⟨C, hC⟩ := D.localDiskL2
  obtain ⟨B, hB, hcomp⟩ := P.correctionBound
  have hcont (j : ℕ) : ContinuousOn (P.H j) (closedBall (1 : ℂ) (1 / 4)) :=
    fun z hz => (P.holomorphic j z hz).continuousAt.continuousWithinAt
  have hbound := localDiskL2_comparison P.H D.R C B hB hcont
    (fun j => (hC j).1) (fun j => (hC j).2) hcomp
  exact ⟨{
    modulus_ge_two := D.modulus_ge_two
    phase := D.approximants.phase
    residue := D.approximants.residue
    H := P.H
    phaseLimit := D.approximants.phase_tendsto
    residueLimit := D.approximants.residue_tendsto
    holomorphic := P.holomorphic
    agreement := P.exactAgreement
    diskBound := hbound
  }⟩

/-- This predicate names the outstanding exact analytical derivation.
It is not substituted for the four selected final assumptions. -/
def GDMRHComparisonProviderSeven : Prop :=
  ∀ L : ℕ, ∀ D : GDMRHSliceSeven L, Nonempty (GDMRHAnalyticComparisonSeven D)

theorem centeredPrimeDiskCofinalSeven_of_gdmrhComparison
    (hG : GDMRHCofinalSeven) (hP : GDMRHComparisonProviderSeven) :
    CenteredPrimeDiskCofinalSeven := by
  intro J hJ
  obtain ⟨j, hj, ⟨D⟩⟩ := hG J hJ
  obtain ⟨P⟩ := hP j.factorial D
  exact ⟨j, hj, centeredPrimeDiskSlice_of_gdmrhComparison D P⟩

end Zeta7GDMRH
