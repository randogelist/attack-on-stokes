import OddZeta.Uniform10r3.Spine.Hankel

/-! Extend a sequence of values on the odd monomials by linearity. -/
noncomputable section
namespace UniformOddZeta

def oddMoment (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then 0 else u (j / 2)

theorem oddMoment_even (u : ℕ → ℝ) (i : ℕ) : oddMoment u (2 * i) = 0 := by
  unfold oddMoment
  rw [if_pos (show (2 * i) % 2 = 0 by omega)]

theorem oddMoment_odd (u : ℕ → ℝ) (i : ℕ) : oddMoment u (2 * i + 1) = u i := by
  unfold oddMoment
  rw [if_neg (show (2 * i + 1) % 2 ≠ 0 by omega), show (2 * i + 1) / 2 = i by omega]

/-- The linear functional vanishing on even powers and reading u on odd powers. -/
def oddFunctional (u : ℕ → ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun j =>
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (oddMoment u j))

theorem oddFunctional_sum (u : ℕ → ℝ) (p : Polynomial ℝ) :
    oddFunctional u p = p.sum (fun j a => a * oddMoment u j) := by
  simp only [oddFunctional, Polynomial.lsum_apply, LinearMap.smulRight_apply,
    LinearMap.id_apply, smul_eq_mul]

theorem oddFunctional_pow (u : ℕ → ℝ) (j : ℕ) :
    oddFunctional u (Polynomial.X ^ j) = oddMoment u j := by
  rw [oddFunctional_sum, Polynomial.sum_def, Polynomial.support_X_pow,
    Finset.sum_singleton, Polynomial.coeff_X_pow_self, one_mul]

theorem oddFunctional_even (u : ℕ → ℝ) (i : ℕ) :
    oddFunctional u (Polynomial.X ^ (2 * i)) = 0 := by
  rw [oddFunctional_pow, oddMoment_even]

theorem oddFunctional_odd (u : ℕ → ℝ) (i : ℕ) :
    oddFunctional u (Polynomial.X ^ (2 * i + 1)) = u i := by
  rw [oddFunctional_pow, oddMoment_odd]

/-- Half of the terms in each consecutive pair vanish. -/
theorem oddFunctional_pairs (u : ℕ → ℝ) (p : Polynomial ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m), p.coeff j * oddMoment u j) =
      ∑ i ∈ Finset.range m, p.coeff (2 * i + 1) * u i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * m.succ = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ,
      oddMoment_even, oddMoment_odd, mul_zero, add_zero]

/-- The even coefficient at degree 2N+2 is allowed and contributes zero. -/
theorem oddFunctional_eval (u : ℕ → ℝ) (p : Polynomial ℝ) (N : ℕ)
    (hp : p.natDegree ≤ 2 * N + 2) :
    2 * oddFunctional u p =
      ∑ i ∈ Finset.range (N + 1), (2 * p.coeff (2 * i + 1)) * u i := by
  have hn : p.natDegree < 2 * (N + 1) + 1 := by omega
  have he := p.sum_over_range' (f := fun j a => a * oddMoment u j)
    (fun _ => zero_mul _) _ hn
  rw [oddFunctional_sum, he, Finset.sum_range_succ, oddMoment_even, mul_zero,
    add_zero, oddFunctional_pairs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end UniformOddZeta
