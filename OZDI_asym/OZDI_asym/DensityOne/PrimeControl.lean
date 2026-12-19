import OZDI_asym.DensityOne.Monomials

/-!
# A quantitative estimate on the linear prime coefficients only

The cutoff q concerns individual primes. The constant C is a bound for
recovering the coefficients of a linear combination on the grid.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def PrimeControl (t q : ℕ) (C : ℝ) : Prop :=
  ∀ a : Index → ℂ, ∀ E : ℝ, 0 ≤ E →
    (∀ p : Nat.Primes, p.val ≤ q → ‖∑ j ∈ grid t, a j * jetAF j p.val‖ ≤ E) →
    ∀ j ∈ grid t, ‖a j‖ ≤ E * C

/-- A left inverse supported on any list of primes below q is sufficient. -/
theorem primeControl_of_weights {t q : ℕ} {C : ℝ} {ι : Type} [Fintype ι]
    (p : ι → Nat.Primes) (hp : ∀ i, (p i).val ≤ q)
    (L : Index → ι → ℂ)
    (hL : ∀ j ∈ grid t, (∑ i, ‖L j i‖) ≤ C)
    (h : ∀ j ∈ grid t, ∀ k ∈ grid t,
      (∑ i, L j i * jetAF k (p i).val) = if j = k then 1 else 0) :
    PrimeControl t q C := by
  intro a E hE he j hj
  let v (i : ι) := ∑ k ∈ grid t, a k * jetAF k (p i).val
  have recover : (∑ i, L j i * v i) = a j := by
    calc
      _ = ∑ k ∈ grid t, a k * ∑ i, L j i * jetAF k (p i).val := by
        simp only [v, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        exact mul_left_comm _ _ _
      _ = a j := by
        rw [Finset.sum_eq_single_of_mem j hj]
        · rw [h j hj j hj, if_pos rfl, mul_one]
        · intro k hk hkj
          rw [h j hj k hk, if_neg (Ne.symm hkj), mul_zero]
  calc
    _ = ‖∑ i, L j i * v i‖ := by rw [recover]
    _ ≤ ∑ i, ‖L j i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖L j i‖ * E := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he _ (hp i)) (norm_nonneg _)
    _ = (∑ i, ‖L j i‖) * E := (Finset.sum_mul _ _ _).symm
    _ ≤ C * E := mul_le_mul_of_nonneg_right (hL j hj) hE
    _ = _ := mul_comm _ _

end Secondgen.Admission.OZDIAsym.DensityOne

end
