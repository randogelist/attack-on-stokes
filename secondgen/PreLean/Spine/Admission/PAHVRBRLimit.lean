import PreLean.Spine.Admission.PAHVRProductSupport

/-!
# First two terms of the odd-zeta multiplier

The first Dirichlet term gives the limit 1. Removing it leaves the
term at 2, whose contribution is `(1 / 8) * (1 / 4) ^ k`.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

private theorem oddZeta_weight_hasSum (k : ℕ) :
    HasSum (fun n => (GP.weight n : ℂ) * (point n : ℂ) ^ k) (zetaJet (k, 0)) := by
  simpa only [shiftedJet, zero_add, GP.feature, mul_zero, pow_zero, div_one, mul_one] using
    shiftedJet_hasSum k (0, 0)

theorem oddZeta_value_limit :
    Tendsto (fun k : ℕ => zetaJet (k, 0)) atTop (𝓝 1) := by
  have hb : Summable (fun n => ‖(GP.weight n : ℂ)‖) := by
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (oddZeta_weight_hasSum 0).summable
  have ht := gp_leading_limit (fun n => (GP.weight n : ℂ)) hb 0
    (fun n hn => (Nat.not_lt_zero n hn).elim)
  rw [show (GP.weight 0 : ℂ) = 1 by norm_num [GP.weight]] at ht
  refine ht.congr' ?_
  filter_upwards with k
  rw [(oddZeta_weight_hasSum k).tsum_eq]
  simp [point]

theorem oddZeta_scaled_limit :
    Tendsto (fun k : ℕ => (4 : ℂ) ^ k * (zetaJet (k, 0) - 1)) atTop (𝓝 (1 / 8)) := by
  let b (n : ℕ) := (GP.weight n : ℂ) - (if n = 0 then 1 else 0)
  have hs (k : ℕ) :
      HasSum (fun n => b n * (point n : ℂ) ^ k) (zetaJet (k, 0) - 1) := by
    refine ((oddZeta_weight_hasSum k).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).congr_fun ?_
    intro n
    by_cases hn : n = 0
    · subst n
      simp [b, point]
    · simp [b, hn]
  have hb : Summable (fun n => ‖b n‖) := by
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (hs 0).summable
  have hzero (n : ℕ) (hn : n < 1) : b n = 0 := by
    rw [Nat.lt_one_iff.mp hn]
    norm_num [b, GP.weight]
  have hfirst : b 1 = 1 / 8 := by norm_num [b, GP.weight]
  have hx : (point 1 : ℂ) = (4 : ℂ)⁻¹ := by norm_num [point]
  have ht := gp_leading_limit b hb 1 hzero
  rw [hfirst] at ht
  refine ht.congr' ?_
  filter_upwards with k
  rw [(hs k).tsum_eq, hx, inv_pow, div_inv_eq_mul, mul_comm]

/-- Multiplication of a relation by the k-th value variable has the same
scaled first correction in every fixed tangent direction. -/
theorem PFunctional_oddZeta_scaled_limit (p : Poly) (hp : Relation p) (h : Index → ℂ) :
    Tendsto (fun k : ℕ => (4 : ℂ) ^ k *
      (PFunctional (MvPolynomial.X (k, 0) * p).vars (MvPolynomial.X (k, 0) * p) h -
        PFunctional p.vars p h)) atTop (𝓝 ((1 / 8 : ℂ) * PFunctional p.vars p h)) := by
  refine (oddZeta_scaled_limit.mul_const (PFunctional p.vars p h)).congr' ?_
  filter_upwards with k
  rw [PFunctional_mul_vars _ p hp h, mul_assoc, sub_mul, one_mul]
  simp only [evalP, MvPolynomial.aeval_X]

end Secondgen.Admission
