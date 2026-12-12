import OddZeta.Uniform10r3.Spine.Extension
import OddZeta.Uniform10r3.Spine.OddFunctional

/-! A recurrence of order s annihilates the corresponding odd functional
by a polynomial of degree exactly 2s, including when s is zero. -/

noncomputable section
namespace UniformOddZeta

def recurrencePoly (s : ℕ) (d : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (s + 1), Polynomial.C (d j) * Polynomial.X ^ (2 * j)

theorem recurrencePoly_top (s : ℕ) (d : ℕ → ℝ) :
    (recurrencePoly s d).coeff (2 * s) = d s := by
  unfold recurrencePoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have h : (∑ j ∈ Finset.range s,
      (Polynomial.C (d j) * Polynomial.X ^ (2 * j)).coeff (2 * s)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  rw [h, zero_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl]

theorem recurrencePoly_above (s : ℕ) (d : ℕ → ℝ) (n : ℕ) (hn : 2 * s < n) :
    (recurrencePoly s d).coeff n = 0 := by
  unfold recurrencePoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

theorem recurrencePoly_degree (s : ℕ) (d : ℕ → ℝ) (hd : d s ≠ 0) :
    recurrencePoly s d ≠ 0 ∧ (recurrencePoly s d).natDegree = 2 * s := by
  have hc : (recurrencePoly s d).coeff (2 * s) ≠ 0 := by
    rw [recurrencePoly_top]
    exact hd
  have hp : recurrencePoly s d ≠ 0 := by
    intro he
    exact hc (by rw [he, Polynomial.coeff_zero])
  refine ⟨hp, le_antisymm ?_ ?_⟩
  · by_contra! h
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp)
      (recurrencePoly_above s d _ h)
  · by_contra! h
    exact hc (Polynomial.coeff_eq_zero_of_natDegree_lt h)

private theorem oddLinear_C (u : ℕ → ℝ) (a : ℝ) (R : Polynomial ℝ) :
    oddFunctional u (Polynomial.C a * R) = a * oddFunctional u R := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem recurrencePoly_annihilates_X (s : ℕ) (u d : ℕ → ℝ)
    (hu : ∀ i, Recurs u d s i) (n : ℕ) :
    oddFunctional u (recurrencePoly s d * Polynomial.X ^ n) = 0 := by
  unfold recurrencePoly
  rw [Finset.sum_mul, map_sum]
  by_cases hn : n % 2 = 0
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_assoc, ← pow_add, oddLinear_C,
      show 2 * j + n = 2 * (n / 2 + j) by omega, oddFunctional_even, mul_zero]
  · have hs : (∑ j ∈ Finset.range (s + 1), u (n / 2 + j) * d j) = 0 := by
      rw [Finset.sum_range_succ]
      exact hu (n / 2)
    refine Eq.trans ?_ hs
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, oddLinear_C,
      show 2 * j + n = 2 * (n / 2 + j) + 1 by omega, oddFunctional_odd, mul_comm]

theorem exists_annihilator (s : ℕ) (u d : ℕ → ℝ) (hd : d s ≠ 0)
    (hu : ∀ i, Recurs u d s i) :
    ∃ P : Polynomial ℝ, P ≠ 0 ∧ P.natDegree = 2 * s ∧
      ∀ Q : Polynomial ℝ, oddFunctional u (P * Q) = 0 := by
  obtain ⟨hp, hdeg⟩ := recurrencePoly_degree s d hd
  refine ⟨recurrencePoly s d, hp, hdeg, ?_⟩
  intro Q
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, map_add, ihp, ihq, zero_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, oddLinear_C,
      recurrencePoly_annihilates_X s u d hu n, mul_zero]

end UniformOddZeta
