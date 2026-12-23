import RHRedWeakPNT.M149.ZeroFormula
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
The averaged primitive logarithmic derivative at 2 has nonpositive sign.
Compatibility of primitive evaluation with multiplication on the subgroup
of coprime conductors gives sign term by term, including at the bad primes.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace GPArithmetic.M149
noncomputable section
open Real Finset DirichletCharacter
variable {q : ℕ} [NeZero q]

/-- Primitive values vanish off the subgroup of characters whose conductors
are coprime to n. On that subgroup, multiplication is compatible with
primitive evaluation, by passing to the lcm of the conductors. -/
def primitiveValue (n : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  χ.primitiveCharacter (n : ZMod χ.conductor)

private theorem primitiveValue_ne (n : ℕ) (χ : DirichletCharacter ℂ q) :
    primitiveValue n χ ≠ 0 ↔ n.Coprime χ.conductor := by
  unfold primitiveValue
  rw [MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime]

private theorem primitiveValue_mul (n : ℕ) (χ ψ : DirichletCharacter ℂ q)
    (hχ : n.Coprime χ.conductor) :
    primitiveValue n (χ * ψ) = primitiveValue n χ * primitiveValue n ψ := by
  by_cases hψ : n.Coprime ψ.conductor
  · have hd := Nat.lcm_dvd χ.conductor_dvd_level ψ.conductor_dvd_level
    have hc : n.Coprime (χ.conductor.lcm ψ.conductor) := by
      exact (hχ.mul_right hψ).coprime_div_right (Nat.gcd_dvd_mul _ _)
    have h := primitiveCharacter_changeLevel_apply hd
      (χ.primitiveCharacter.mul ψ.primitiveCharacter) (n : ℤ)
    rw [DirichletCharacter.mul, MonoidHom.map_mul, ← changeLevel_trans, ← changeLevel_trans,
      changeLevel_primitiveCharacter, changeLevel_primitiveCharacter,
      primitiveCharacter_apply_of_isCoprime _ hc.isCoprime, MulChar.mul_apply,
      changeLevel_eq_cast_of_dvd' _ _ hc.isCoprime,
      changeLevel_eq_cast_of_dvd' _ _ hc.isCoprime] at h
    unfold primitiveValue
    simp only [Int.cast_natCast] at h
    exact h
  · have he : ¬ n.Coprime (χ * ψ).conductor := by
      intro hh
      have hi : n.Coprime χ⁻¹.conductor := by rwa [conductor_inv]
      have h' : n.Coprime (χ⁻¹ * (χ * ψ)).conductor :=
        Nat.Coprime.of_dvd_right (conductor_mul_dvd_lcm_conductor _ _)
          ((hi.mul_right hh).coprime_div_right (Nat.gcd_dvd_mul _ _))
      exact hψ (by simpa only [inv_mul_cancel_left] using h')
    rw [not_ne_iff.mp (mt (primitiveValue_ne _ _).mp he),
      not_ne_iff.mp (mt (primitiveValue_ne _ _).mp hψ), mul_zero]

theorem primitiveValue_sum_nonneg (q : ℕ) [NeZero q] (n : ℕ) :
    0 ≤ ∑ χ : DirichletCharacter ℂ q, (primitiveValue n χ).re := by
  by_cases h : ∃ χ : DirichletCharacter ℂ q, primitiveValue n χ ≠ 0 ∧ primitiveValue n χ ≠ 1
  · obtain ⟨χ,hχ,he⟩ := h
    have hs : ∑ ψ : DirichletCharacter ℂ q, primitiveValue n ψ = 0 := by
      refine eq_zero_of_mul_eq_self_left he ?_
      rw [Finset.mul_sum]
      exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun ψ =>
        (primitiveValue_mul n χ ψ ((primitiveValue_ne _ _).mp hχ)).symm
    rw [← Complex.re_sum, hs, Complex.zero_re]
  · refine Finset.sum_nonneg fun χ _ => ?_
    by_cases hχ : primitiveValue n χ = 0
    · simp [hχ]
    · have he : primitiveValue n χ = 1 := by
        by_contra hn
        exact h ⟨χ,hχ,hn⟩
      simp [he]

theorem slope_expansion (χ : DirichletCharacter ℂ q) :
    HasSum (fun n : ℕ => (χ (n : ZMod q)).re * ArithmeticFunction.vonMangoldt n / (n : ℝ)^2)
      (-(deriv (LFunction χ) 2 / LFunction χ 2).re) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := LSeriesSummable_twist_vonMangoldt χ hs
  unfold LSeriesSummable at h
  rw [deriv_LFunction_eq_deriv_LSeries _ hs, LFunction_eq_LSeries _ hs, ← Complex.neg_re,
    ← neg_div, ← LSeries_twist_vonMangoldt_eq _ hs]
  refine (Complex.hasSum_re h.hasSum).congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_two]
  change _ = (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^2).re
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem primitiveSlope_nonpos (q : ℕ) [NeZero q] : primitiveSlope q ≤ 0 := by
  let f := fun (χ : DirichletCharacter ℂ q) (n : ℕ) =>
    (primitiveValue n χ).re * ArithmeticFunction.vonMangoldt n / (n : ℝ)^2
  have h : HasSum (fun n : ℕ => ∑ χ : DirichletCharacter ℂ q, f χ n) (-primitiveSlope q) := by
    unfold primitiveSlope
    rw [← Finset.sum_neg_distrib]
    refine hasSum_sum (f := f) fun χ _ => ?_
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact slope_expansion χ.primitiveCharacter
  apply neg_nonneg.mp
  rw [← h.tsum_eq]
  refine tsum_nonneg fun n => ?_
  unfold f
  rw [← Finset.sum_div, ← Finset.sum_mul]
  exact div_nonneg (mul_nonneg (primitiveValue_sum_nonneg q n)
    ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)

theorem eulerSlope (q : ℕ) [NeZero q] (hq : 3 ≤ q) : primitiveSlope q ≤ 0 :=
  primitiveSlope_nonpos q

#print axioms primitiveValue_sum_nonneg
#print axioms slope_expansion
#print axioms eulerSlope
end
end GPArithmetic.M149
