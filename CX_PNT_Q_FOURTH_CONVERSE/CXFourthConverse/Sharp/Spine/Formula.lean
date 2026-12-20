import CXFourthConverse.Sharp.Spine.Even

/-!
Numerical analytic inputs. The truncations are the existing conductor-one
boxes, with the same multiplicities in the two sums. Both hypotheses are
formulated independently of RH.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open RHRed RHRed.Box RHRed.FourthConverse

def primitiveTerm (n : ℕ) (z : ℂ) : ℝ :=
  ((mult z : ℂ) * (((n : ℂ) ^ (z+1) / z) / (z+1))).re

def xiTerm (z : ℂ) : ℝ := 2 * z.re * mult z / ‖z‖^2

/-- Finite-height consequence of the completed xi logarithmic derivative. -/
def XiMass : Prop :=
  ∀ (T : ℝ) (hT : 2 ≤ T), (∑ z ∈ (zeros_finite hT).toFinset, xiTerm z) ≤ 1/20

/-- Integrated formula up to a bounded elementary remainder. The linear
coefficient is common to all n. The height may depend on n and ε. -/
def TruncatedPrimitive : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∃ hT : 2 ≤ T,
    |primeSum n - ((n : ℝ)^2/2 - c*n) +
      ∑ z ∈ (zeros_finite hT).toFinset, primitiveTerm n z| ≤ 4 + ε

private theorem weight_le_xi {z : ℂ} (hz : z.re = 1/2) :
    weight z ≤ xiTerm z := by
  have hr : 0 < z.re := by rw [hz]; norm_num
  have hp : 0 < ‖z‖ := hr.trans_le (Complex.re_le_norm z)
  have hs : ‖z‖^2 ≤ ‖z+1‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, hz]
    linarith
  have hnorm : ‖z‖ ≤ ‖z+1‖ := by
    nlinarith only [hs, hp, norm_nonneg (z+1)]
  unfold weight xiTerm
  calc
    _ ≤ mult z / ‖z‖ / ‖z‖ :=
      div_le_div_of_nonneg_left (div_nonneg (mult_nonneg z) hp.le) hp hnorm
    _ = _ := by rw [hz, sq]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

private theorem primitive_term_le (hrh : _root_.RiemannHypothesis)
    {n : ℕ} (hn : 1 ≤ n) {T : ℝ} {z : ℂ} (hz : z ∈ zeros T) :
    |primitiveTerm n z| ≤ (n : ℝ) * Real.sqrt n * xiTerm z := by
  have hline := zero_re_of_rh hrh hz
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : ‖(n : ℂ)^(z+1)‖ = (n : ℝ) * Real.sqrt n := by
    rw [Complex.norm_natCast_cpow_of_pos hn, Complex.add_re, Complex.one_re,
      Real.rpow_add hn', Real.rpow_one, hline, ← Real.sqrt_eq_rpow, mul_comm]
  unfold primitiveTerm
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg (mult_nonneg z), norm_div, norm_div, he]
  calc
    _ = (n : ℝ) * Real.sqrt n * weight z := by
      simp only [weight, div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_le_xi hline) (by positivity)

theorem primitive_sum_le (hrh : _root_.RiemannHypothesis) (hm : XiMass)
    {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 2 ≤ T) :
    |∑ z ∈ (zeros_finite hT).toFinset, primitiveTerm n z| ≤
      (n : ℝ)*Real.sqrt n/20 := by
  let Z := (zeros_finite hT).toFinset
  calc
    _ ≤ ∑ z ∈ Z, |primitiveTerm n z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Z, (n : ℝ)*Real.sqrt n * xiTerm z := by
      refine Finset.sum_le_sum fun z hz => ?_
      exact primitive_term_le hrh hn ((zeros_finite hT).mem_toFinset.mp hz)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hm T hT)
        (show 0 ≤ (n : ℝ)*Real.sqrt n by positivity)).trans_eq (by ring)

theorem envelope_of_formula (hf : TruncatedPrimitive) (hm : XiMass)
    (hrh : _root_.RiemannHypothesis) : CenteredPsiEnvelope := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp [primeSum_eq_prefix]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  let E := primeSum n - ((n : ℝ)^2/2 - c*n)
  let B := (n : ℝ)*Real.sqrt n/20
  change |E| ≤ B + 4
  by_contra! h
  let ε := (|E| - (B+4))/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨T, hT, hs⟩ := hc n hn' ε hε
  let S := ∑ z ∈ (zeros_finite hT).toFinset, primitiveTerm n z
  change |E+S| ≤ 4+ε at hs
  have hS : |S| ≤ B := primitive_sum_le hrh hm hn' hT
  have htri : |E| ≤ |E+S| + |S| := by
    simpa only [add_sub_cancel_right] using (abs_sub (E+S) S)
  dsimp only [ε] at hs
  linarith only [h, hs, hS, htri]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
