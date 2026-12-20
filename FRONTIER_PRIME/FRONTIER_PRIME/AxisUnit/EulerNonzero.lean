import FRONTIER_PRIME.AxisUnit.EulerFactor

/-! At positive even samples all the finite Euler products lie on the real ray [1,∞). -/

namespace FrontierPrime.AU
open Filter
open scoped Topology
set_option autoImplicit false

private theorem euler_factor_real {m n j : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (q : ℕ) : ∃ x : ℝ, 1 ≤ x ∧ eulerFactor m n q (2 * (j : ℂ)) = (x : ℂ) := by
  by_cases hq : q.Prime
  · have hf : 0 < (UC.inertiaDegree m n q : ℝ) := by
      exact_mod_cast (UC.local_facts hm hn hq).1
    have hl : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    let a := -(UC.inertiaDegree m n q : ℝ) * Real.log (q : ℝ) * (2 * (j : ℝ))
    have ha : a < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hf) hl)
        (mul_pos (by norm_num : (0 : ℝ) < 2) hj')
    have hp : 0 < 1 - Real.exp a := sub_pos.mpr (Real.exp_lt_one_iff.mpr ha)
    have hi : 1 ≤ (1 - Real.exp a)⁻¹ := by
      rw [← one_div, le_div_iff₀ hp, one_mul]
      exact sub_le_self _ (Real.exp_pos _).le
    refine ⟨((1 - Real.exp a) ^ UC.primesAbove m n q)⁻¹, ?_, ?_⟩
    · rw [← inv_pow]
      exact one_le_pow₀ hi
    · simp only [eulerFactor, if_pos hq, a, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  · exact ⟨1, le_rfl, by simp [eulerFactor, hq]⟩

private theorem prod_real_ge_one (f : ℕ → ℂ)
    (hf : ∀ q, ∃ x : ℝ, 1 ≤ x ∧ f q = (x : ℂ)) (S : Finset ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ (∏ q ∈ S, f q) = (x : ℂ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert q S hq ih =>
    obtain ⟨x, hx, ex⟩ := hf q
    obtain ⟨y, hy, ey⟩ := ih
    refine ⟨x * y, ?_, ?_⟩
    · exact hx.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hy (zero_le_one.trans hx))
    · rw [Finset.prod_insert hq, ex, ey, Complex.ofReal_mul]

theorem euler_nonzero {m n j : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hj : 1 ≤ j)
    {L : ℂ} (h : HasProd (fun q => eulerFactor m n q (2 * (j : ℂ))) L) : L ≠ 0 := by
  let f := fun q => eulerFactor m n q (2 * (j : ℂ))
  have ht : Tendsto (fun S : Finset ℕ => ∏ q ∈ S, f q) atTop (𝓝 L) := h
  have hr : Tendsto (fun S : Finset ℕ => (∏ q ∈ S, f q).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp ht
  have hl : 1 ≤ L.re := by
    refine ge_of_tendsto' hr ?_
    intro S
    obtain ⟨x, hx, ex⟩ := prod_real_ge_one f (euler_factor_real hm hn hj) S
    simpa only [ex, Complex.ofReal_re] using hx
  intro he
  rw [he, Complex.zero_re] at hl
  norm_num at hl

end FrontierPrime.AU
