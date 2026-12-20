import CXFourthConverse.Sharp.Spine.Even
import CXFourthConverse.Sharp.Spine.OddSum
import CXFourthConverse.Sharp.Spine.OddBudget
import CXFourthConverse.Sharp.Spine.Test

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open RHRed

private theorem all_power_cost (m : ℕ) (hm : 32 ≤ m) :
    primeSum (m^4) - logC (m^4) ≤
      evenMass (m^2) + (7/5 : ℝ)*(198/1024)*(m : ℝ)^6 := by
  have hx : (32 : ℝ) ≤ m := by exact_mod_cast hm
  let R : ℝ := (7/5 : ℝ)*(198/1024)*(m : ℝ)^2
  have hs : (∑ k ∈ Finset.range (m^4), (Chebyshev.psi k - Chebyshev.theta k)) ≤
      ∑ k ∈ Finset.range (m^4), (Chebyshev.psi (Real.sqrt k) + R) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm : (k : ℝ) ≤ (m : ℝ)^4 := by exact_mod_cast (Finset.mem_range.mp hk).le
    exact (odd_sum m k hx (Nat.cast_nonneg _) hkm).trans
      (add_le_add le_rfl (odd_budget m hx))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    Nat.cast_pow] at hs
  rw [primeSum_eq_prefix, logC_eq_prefix, ← Finset.sum_sub_distrib,
    evenMass, show (m^2)^2 = m^4 by ring]
  refine hs.trans (le_of_eq ?_)
  dsimp only [R]
  ring

private theorem numerical_tail (x : ℝ) (hx : 32 ≤ x) :
    x^6/20 + 4 + (2/3)*x^6 + (3/20)*x^5 + 16*x^2 +
      (7/5)*(198/1024)*x^6 ≤ (993/1000)*x^6 := by
  have hx0 : 0 ≤ x := by linarith
  have h5 := mul_le_mul_of_nonneg_right hx (show 0 ≤ x^5 by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hx 4) (sq_nonneg x)
  have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hx 6
  linarith only [h5, h2, h6]

/-- At each large fourth power the two occurrences of c*m^4 cancel. -/
theorem deficit_of_envelope (h : CenteredPsiEnvelope) (m : ℕ) (hm : 32 ≤ m) :
    DeficitLE m (993/1000) := by
  obtain ⟨c, hc⟩ := h
  have hx : (32 : ℝ) ≤ m := by exact_mod_cast hm
  have hP := (abs_le.mp (hc (m^4))).1
  have he := even_bound c hc (m^2) (one_le_pow₀ (by omega : 1 ≤ m))
  have hs : Real.sqrt ((m : ℝ)^4) = (m : ℝ)^2 := by
    rw [show (m : ℝ)^4 = ((m : ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg (m : ℝ))]
  rw [Nat.cast_pow, hs] at hP
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)] at he
  unfold DeficitLE
  linarith only [hP, he, all_power_cost m hm, numerical_tail m hx]

theorem test_of_envelope (h : CenteredPsiEnvelope) {m : ℕ} (hm : 32 ≤ m) :
    Test m := by
  apply test_of_deficit (by omega : 1 ≤ m) (deficit_of_envelope h m hm)
  have hx : (32 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) hx 2]

theorem from_six (hp : Prefix) (h : CenteredPsiEnvelope) : From 6 := by
  intro m hm
  rcases lt_or_ge m 32 with hs | hs
  · exact test_of_prefix hp hm hs
  · exact test_of_envelope h hs

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
