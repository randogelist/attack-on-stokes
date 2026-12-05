import LanglandsAssembly.AHVRPNTFixedResponseL1
import LanglandsAssembly.AHVRPNTMovingAbelEndpointIdentity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Topology

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelAnchor

open AHVRPNTSharpCutoff
open AHVRPNTFixedResponseL1
open AHVRPNTMovingAbelEndpointIdentity

private theorem digamma_continuousAt_of_re_pos
    (z : ℂ) (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z := by
  have hG :
      DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    apply
      (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hm
    have hh := congrArg Complex.re hm
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    change 0 < w.re at hw
    simp only [Complex.neg_re, Complex.natCast_re] at hh
    linarith
  have hopen : IsOpen {w : ℂ | 0 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticAt ℂ Complex.Gamma z :=
    hG.analyticAt (hopen.mem_nhds hz)
  have hc :
      ContinuousAt
        (fun w : ℂ =>
          deriv Complex.Gamma w / Complex.Gamma w) z :=
    ha.deriv.continuousAt.div ha.continuousAt
      (Complex.Gamma_ne_zero_of_re_pos hz)
  simpa only [Complex.digamma_def, logDeriv_apply] using hc

/-- The completion correction is continuous throughout the right half-plane. -/
theorem COMPLETION_CORRECTION_CONTINUOUS_ON_RIGHT
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ContinuousOn (completionCorrection χ)
      {s : ℂ | 0 < s.re} := by
  classical
  intro s hs
  let parity : ℂ := if χ.Even then 0 else 1
  have hp : 0 ≤ parity.re := by
    dsimp [parity]
    split_ifs <;> norm_num
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs
  have harg :
      0 < ((s + parity) / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re, Complex.add_re]
    positivity
  have hd :
      ContinuousAt
        (fun z : ℂ => Complex.digamma ((z + parity) / 2)) s :=
    (digamma_continuousAt_of_re_pos _ harg).comp
      ((continuousAt_id.add continuousAt_const).div_const _)
  have hi :
      ContinuousAt (fun z : ℂ => z⁻¹) s :=
    continuousAt_id.inv₀ hs0
  change ContinuousWithinAt
    (fun z : ℂ =>
      (if q = 1 then z⁻¹ else 0) +
        (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 +
        Complex.digamma ((z + parity) / 2) / 2)
    {s : ℂ | 0 < s.re} s
  by_cases hq : q = 1
  · simp only [if_pos hq]
    exact ((hi.add continuousAt_const).add
      (hd.div_const _)).continuousWithinAt
  · simp only [if_neg hq, zero_add]
    exact (continuousAt_const.add
      (hd.div_const _)).continuousWithinAt

/-- At cutoff one the corrected prime sum is identically zero. -/
theorem CORRECTED_PRIME_SUM_ONE_EQ_ZERO
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) :
    correctedPrimeSum χ 1 s = 0 := by
  unfold correctedPrimeSum primeSum
  simp [twistCoeff]

theorem FIXED_RESPONSE_ONE_EQ_CORRECTION
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) :
    fixedResponse χ 1 b t =
      (completionCorrection χ (point b t)).re := by
  unfold fixedResponse
  rw [CORRECTED_PRIME_SUM_ONE_EQ_ZERO]
  simp

/-- The only finite anchor required by Moving Abel. -/
def MovingAbelAnchorBound
    {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ T ε : ℝ, 0 < T → 0 < ε →
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ b : ℝ, 0 < b → b ≤ ε →
        localL1 (fixedResponse χ 1 b) T ≤ D

/-- The cutoff-one anchor is theoremically bounded by compactness. -/
theorem MOVING_ABEL_ANCHOR_BOUND_NATIVE
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    MovingAbelAnchorBound χ := by
  intro T ε hT hε
  let K : Set (ℝ × ℝ) :=
    Icc (0 : ℝ) ε ×ˢ Icc (-T) T
  have hK : IsCompact K :=
    isCompact_Icc.prod isCompact_Icc
  have hpoint :
      Continuous (fun p : ℝ × ℝ => point p.1 p.2) := by
    unfold point
    fun_prop
  have hmaps :
      MapsTo (fun p : ℝ × ℝ => point p.1 p.2)
        K {s : ℂ | 0 < s.re} := by
    intro p hp
    have hb : 0 ≤ p.1 := hp.1.1
    simp only [point, Complex.mk_re]
    linarith
  have hcont :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          completionCorrection χ (point p.1 p.2)) K :=
    (COMPLETION_CORRECTION_CONTINUOUS_ON_RIGHT χ).comp
      hpoint.continuousOn hmaps
  obtain ⟨C0, hC0⟩ :=
    hK.exists_bound_of_continuousOn hcont
  let C : ℝ := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound :
      ∀ b : ℝ, 0 ≤ b → b ≤ ε →
        ∀ t : ℝ, t ∈ Icc (-T) T →
          |fixedResponse χ 1 b t| ≤ C := by
    intro b hb0 hbε t ht
    have hp : (b, t) ∈ K :=
      ⟨⟨hb0, hbε⟩, ht⟩
    have hc :=
      (hC0 (b, t) hp).trans (le_max_left _ _)
    rw [FIXED_RESPONSE_ONE_EQ_CORRECTION]
    exact (Complex.abs_re_le_norm _).trans hc
  let D : ℝ := (2 * T) * C
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨D, hD, ?_⟩
  intro b hb hbε
  have hresp :
      Continuous (fixedResponse χ 1 b) :=
    FIXED_RESPONSE_CONTINUOUS χ 1 (by omega) b hb
  have hint :
      Integrable (fun t => |fixedResponse χ 1 b t|)
        (volume.restrict (Icc (-T) T)) :=
    hresp.abs.continuousOn.integrableOn_Icc
  have hmono :
      (∫ t, |fixedResponse χ 1 b t|
        ∂volume.restrict (Icc (-T) T)) ≤
      ∫ _t : ℝ, C
        ∂volume.restrict (Icc (-T) T) := by
    apply integral_mono
    · exact hint
    · exact integrable_const C
    · exact Filter.Eventually.of_forall (fun t => by
        exact hbound b hb.le hbε t (by
          by_cases ht : t ∈ Icc (-T) T
          · exact ht
          · -- Outside the restricted measure this branch is irrelevant.
            exact ⟨by linarith, by linarith⟩))
  unfold localL1
  calc
    (∫ t in Icc (-T) T, |fixedResponse χ 1 b t|)
        ≤ ∫ _t : ℝ, C
          ∂volume.restrict (Icc (-T) T) := hmono
    _ = D := by
      have hI : -T ≤ T := by linarith
      simp only [integral_const, MeasurableSet.univ,
        measureReal_restrict_apply, univ_inter,
        Real.volume_real_Icc_of_le hI, smul_eq_mul]
      dsimp [D]
      ring

#print axioms COMPLETION_CORRECTION_CONTINUOUS_ON_RIGHT
#print axioms CORRECTED_PRIME_SUM_ONE_EQ_ZERO
#print axioms MOVING_ABEL_ANCHOR_BOUND_NATIVE

end AHVRPNTMovingAbelAnchor
end LanglandsAssembly
