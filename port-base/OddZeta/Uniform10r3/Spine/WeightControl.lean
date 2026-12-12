import OddZeta.Uniform10r3.Spine.ProfileBound
import OddZeta.Uniform10r3.Spine.WeightDistortion
import OddZeta.Uniform10r3.Spine.WeightBudget
import OddZeta.Uniform10r3.Spine.WeightCriterion

/-! A constant overhead per reciprocal node is sufficient.
The degree identity cancels the 2rM contribution exactly. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Filter

def budget (r : ℕ) : ℝ := 2 * (1 + (r:ℝ) + 5 * (cutoff r:ℝ))

theorem factor_count (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    factorCount r t = 1 + r + cutoff r + 4 * (cutoff r * poleEnd t) := by
  unfold factorCount
  rw [← degree_identity r t hr h3]
  ring

theorem circle_overhead (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (u : ℂ) (hu : ‖u‖ = rad t) :
    ‖u‖ ≤ 1 / 2 ∧ (Real.exp (2*‖u‖))^(factorCount r t) ≤ Real.exp (budget r) := by
  have hm : (2:ℝ) ≤ M t := by exact_mod_cast (show 2 ≤ M t by unfold M; omega)
  have hp : (0:ℝ) < M t := by linarith
  have ho : (1:ℝ) ≤ M t := by linarith
  have ha : (poleEnd t:ℝ) ≤ M t := by
    exact_mod_cast (show poleEnd t ≤ M t by unfold M poleEnd; omega)
  have hs : ‖u‖ ≤ (M t:ℝ)⁻¹ := by
    rw [hu, rad, inv_pow]
    have h3' := pow_le_pow_right₀ ho (show 1 ≤ 3 by decide)
    rw [pow_one] at h3'
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hp h3'
  have hb : (factorCount r t : ℝ) ≤ (1 + (r:ℝ) + 5*(cutoff r:ℝ))*M t := by
    rw [factor_count r t hr h3]
    push_cast
    nlinarith only [ho, mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (cutoff r)),
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (cutoff r))]
  constructor
  · exact hs.trans (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hm)
  · rw [← Real.exp_nat_mul, Real.exp_le_exp]
    calc
      _ ≤ ((1 + (r:ℝ) + 5*(cutoff r:ℝ))*M t) * (2*(M t:ℝ)⁻¹) :=
        mul_le_mul hb (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity) (by positivity)
      _ = budget r := by unfold budget; field_simp <;> ring

theorem circle_weight (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t) (m : ℕ) :
    circleWeight r t m (realEnvelope r t (5 * (cutoff r:ℝ) + budget r) m) := by
  intro u hu
  obtain ⟨hl, hh⟩ := circle_overhead r t hr h3 ht u hu
  have hx : (M t:ℝ)+1 ≤ endpoint t m := by
    unfold endpoint
    exact_mod_cast (show M t + 1 ≤ M t + 1 + m by omega)
  have hp : (M t:ℝ) < endpoint t m := by linarith only [hx]
  have hx0 := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  refine (wc_distortion r t (endpoint t m) u hx hl).trans ?_
  refine (mul_le_mul (real_weight_le r t hr h3 ht _ hp) hh (by positivity)
    (by positivity)).trans ?_
  unfold realEnvelope fieldTerm
  simp only [Real.exp_add]
  exact le_of_eq (by ring)

theorem weight_estimate (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) : WeightEstimate r := by
  refine ⟨1, zero_le_one, ?_⟩
  let D := 5 * (cutoff r:ℝ) + budget r
  filter_upwards [eventually_ge_atTop 1, weight_budget r h3 D] with t ht he
  exact ⟨realEnvelope r t D, realEnvelope_nonneg r t D, circle_weight r t hr h3 ht, he⟩

theorem finite_upper (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) : FiniteUpper r :=
  finite_upper_of_weight r hr h3 (weight_estimate r hr h3)

#print axioms UniformOddZeta.Sampling.weight_estimate
#print axioms UniformOddZeta.Sampling.finite_upper
end UniformOddZeta.Sampling
