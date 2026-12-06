import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace LanglandsAssembly
namespace AHVRPNTFixedResponseL1

open AHVRPNTSharpCutoff

/-!
# Compact-height L1 realization of fixed-abscissa responses

For b>0 and positive cutoff X, the literal fixed response is continuous in
the height variable. Hence it defines an L1 vector on every compact height
interval. Successor indexing matches the already-built boundary L1 sequence:

  fixedResponseL1 n  <->  cutoff n+1,
  boundaryL1 n       <->  cutoff n+1.

This is finite-cutoff analytic bookkeeping only.
-/

theorem fixedPoint_continuous (b : ℝ) :
    Continuous (fun t : ℝ => point b t) := by
  have he : (fun t : ℝ => point b t) = fun t : ℝ =>
      (((1 / 2 : ℝ) + b : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp [point, Complex.mul_re, Complex.mul_im]
  rw [he]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem fixedPoint_re_pos (b t : ℝ) (hb : 0 < b) :
    0 < (point b t).re := by
  simp [point]
  linarith

private theorem finitePrimeSum_fixed_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (b : ℝ) :
    Continuous (fun t => primeSum χ X (point b t)) := by
  unfold primeSum
  apply continuous_finsetSum
  intro n hn
  by_cases h : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero h]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast h
    letI : NeZero (n : ℂ) := ⟨hn'⟩
    exact continuous_const.div₀
      ((continuous_const_cpow (n : ℂ)).comp
        (fixedPoint_continuous b))
      (fun t => Complex.cpow_ne_zero_iff.mpr (.inl hn'))

private theorem principalFixedCorrection_continuous
    (X : ℕ) (hX : 1 ≤ X) (b : ℝ) (hb : 0 < b) :
    Continuous (fun t : ℝ =>
      ∫ u in (1 : ℝ)..(X : ℝ),
        (u : ℂ) ^ (-(point b t))) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  apply intervalIntegral.continuous_of_dominated_interval
    (μ := volume) (bound := fun _ : ℝ => (1 : ℝ))
  · intro t
    have hm :
        Measurable (fun u : ℝ =>
          (u : ℂ) ^ (-(point b t))) :=
      Complex.continuous_ofReal.measurable.pow measurable_const
    exact hm.aestronglyMeasurable
  · intro t
    apply Filter.Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hX1] at hu
    have hu1 : 1 ≤ u := hu.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos
      (zero_lt_one.trans_le hu1)]
    apply Real.rpow_le_one_of_one_le_of_nonpos hu1
    rw [Complex.neg_re]
    exact neg_nonpos.mpr (fixedPoint_re_pos b t hb).le
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hX1] at hu
    have hu0 : 0 < u := zero_lt_one.trans hu.1
    letI : NeZero (u : ℂ) :=
      ⟨Complex.ofReal_ne_zero.mpr hu0.ne'⟩
    exact
      (continuous_const_cpow (u : ℂ)).comp
        (fixedPoint_continuous b).neg

private theorem correctedPrimeSum_fixed_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (hX : 1 ≤ X) (b : ℝ) (hb : 0 < b) :
    Continuous (fun t =>
      correctedPrimeSum χ X (point b t)) := by
  unfold correctedPrimeSum
  by_cases hq : q = 1
  · simp only [if_pos hq]
    exact
      (finitePrimeSum_fixed_continuous χ X b).sub
        (principalFixedCorrection_continuous X hX b hb)
  · simp only [if_neg hq, sub_zero]
    exact finitePrimeSum_fixed_continuous χ X b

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
  change ContinuousAt (fun w : ℂ => deriv Complex.Gamma w / Complex.Gamma w) z
  exact hc

private theorem completionCorrection_fixed_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℝ) (hb : 0 < b) :
    Continuous (fun t =>
      completionCorrection χ (point b t)) := by
  classical
  let parity : ℂ := if χ.Even then 0 else 1
  have hp : 0 ≤ parity.re := by
    dsimp [parity]
    split_ifs <;> norm_num
  have ha :
      Continuous (fun t =>
        (point b t + parity) / 2) :=
    ((fixedPoint_continuous b).add continuous_const).div_const _
  have hd :
      Continuous (fun t =>
        Complex.digamma ((point b t + parity) / 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hpos :
        0 < ((point b t + parity) / 2).re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.div_ofReal_re, Complex.add_re]
      have hs := fixedPoint_re_pos b t hb
      positivity
    exact ContinuousAt.comp'
      (f := fun u : ℝ => (point b u + parity) / 2)
      (g := Complex.digamma) (x := t)
      (digamma_continuousAt_of_re_pos _ hpos) ha.continuousAt
  have hi :
      Continuous (fun t => (point b t)⁻¹) :=
    (fixedPoint_continuous b).inv₀ (fun t h => by
      have hh := congrArg Complex.re h
      have hs := fixedPoint_re_pos b t hb
      simp only [Complex.zero_re] at hh
      linarith)
  change Continuous (fun t =>
    (if q = 1 then (point b t)⁻¹ else 0) +
      (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 +
      Complex.digamma ((point b t + parity) / 2) / 2)
  by_cases hq : q = 1
  · simp only [if_pos hq]
    exact (hi.add continuous_const).add (hd.div_const _)
  · simp only [if_neg hq, zero_add]
    exact continuous_const.add (hd.div_const _)

/-- Continuity of the actual fixed response at every positive cutoff. -/
theorem FIXED_RESPONSE_CONTINUOUS
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (hX : 1 ≤ X)
    (b : ℝ) (hb : 0 < b) :
    Continuous (fixedResponse χ X b) :=
  Complex.continuous_re.comp
    ((completionCorrection_fixed_continuous χ b hb).sub
      (correctedPrimeSum_fixed_continuous χ X hX b hb))

/-- Successor-indexed fixed-response integrability on the compact height window. -/
def fixedResponseIntegrable
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable (fixedResponse χ (n + 1) b)
      (volume.restrict (Icc (-T) T)) :=
  ((FIXED_RESPONSE_CONTINUOUS χ (n + 1) (by omega) b hb).continuousOn.integrableOn_Icc).integrable

/-- Successor-indexed compact-height L1 fixed response. -/
def fixedResponseL1
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b) (n : ℕ) :
    ℝ →₁[volume.restrict (Icc (-T) T)] ℝ :=
  (fixedResponseIntegrable χ T b hb n).toL1
    (fixedResponse χ (n + 1) b)

/-- L1 norm of a difference is the frozen local-L1 response difference. -/
theorem norm_fixedResponseL1_sub
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b)
    (n m : ℕ) :
    ‖fixedResponseL1 χ T b hb n -
        fixedResponseL1 χ T b hb m‖ =
      localL1
        (fun t =>
          fixedResponse χ (n + 1) b t -
            fixedResponse χ (m + 1) b t) T := by
  unfold fixedResponseL1 localL1
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards
    [Lp.coeFn_sub
      ((fixedResponseIntegrable χ T b hb n).toL1 (fixedResponse χ (n + 1) b))
      ((fixedResponseIntegrable χ T b hb m).toL1 (fixedResponse χ (m + 1) b)),
     (fixedResponseIntegrable χ T b hb n).coeFn_toL1,
     (fixedResponseIntegrable χ T b hb m).coeFn_toL1]
    with t hsub hn hm
  simp only [hsub, Pi.sub_apply, hn, hm, Real.norm_eq_abs]

end AHVRPNTFixedResponseL1
end LanglandsAssembly
