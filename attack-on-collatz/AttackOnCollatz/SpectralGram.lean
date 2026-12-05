import Mathlib

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate

namespace AttackOnCollatz.SpectralGram

/-- Finite Schur bound with no separation or simplicity assumption on
the frequency index. Repeated frequencies may be separate indices. -/
theorem finite_symmetric_row_bound {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (K : ι → ι → ℝ) (M : ℝ)
    (hK : ∀ i∈S, ∀ j∈S, 0≤K i j)
    (hsym : ∀ i∈S, ∀ j∈S, K i j=K j i)
    (hrow : ∀ i∈S, (∑ j∈S,K i j)≤M) :
    (∑ i∈S,∑ j∈S,a i*a j*K i j)≤M*(∑ i∈S,(a i)^2) := by
  let U := ∑ i∈S,∑ j∈S,(a i)^2*K i j
  let V := ∑ i∈S,∑ j∈S,(a j)^2*K i j
  have huv : U=V := by
    dsimp [U,V]
    rw [show (∑ i∈S,∑ j∈S,(a j)^2*K i j)=
      ∑ j∈S,∑ i∈S,(a j)^2*K i j from Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym i hi j hj]
  have hU : U≤M*(∑ i∈S,(a i)^2) := by
    dsimp [U]
    calc
      _=∑ i∈S,(a i)^2*(∑ j∈S,K i j) := by simp only [Finset.mul_sum]
      _≤∑ i∈S,(a i)^2*M := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
      _=_ := by rw [←Finset.sum_mul,mul_comm]
  calc
    _≤∑ i∈S,∑ j∈S,(((a i)^2+(a j)^2)*K i j)/2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hh : 2*(a i*a j)≤(a i)^2+(a j)^2 := by
        nlinarith only [sq_nonneg (a i-a j)]
      have hm := mul_le_mul_of_nonneg_right hh (hK i hi j hj)
      linarith
    _=(U+V)/2 := by
      simp only [div_eq_mul_inv,add_mul,Finset.sum_mul,Finset.sum_add_distrib,U,V]
    _=U := by rw [←huv]; ring
    _≤_ := hU

/-- The actual complex quadratic form, with absolute row sums.
For a Hermitian Gram kernel, norm symmetry is automatic. -/
theorem finite_complex_gram_bound {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (G : ι → ι → ℂ) (M : ℝ)
    (hsym : ∀ i∈S, ∀ j∈S, ‖G i j‖=‖G j i‖)
    (hrow : ∀ i∈S, (∑ j∈S,‖G i j‖)≤M) :
    ‖∑ i∈S,∑ j∈S,a i*conj (a j)*G i j‖≤
      M*(∑ i∈S,‖a i‖^2) := by
  calc
    _≤∑ i∈S,‖∑ j∈S,a i*conj (a j)*G i j‖ := norm_sum_le _ _
    _≤∑ i∈S,∑ j∈S,‖a i*conj (a j)*G i j‖ := by
      exact Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _=∑ i∈S,∑ j∈S,‖a i‖*‖a j‖*‖G i j‖ := by
      simp only [norm_mul,Complex.norm_conj]
    _≤_ := finite_symmetric_row_bound S (fun i => ‖a i‖)
      (fun i j => ‖G i j‖) M (fun _ _ _ _ => norm_nonneg _) hsym hrow

/-- A positive, summable kernel majorant is sufficient for the
Schur estimate. The arithmetic unit-bin estimate supplies the row cap. -/
theorem finite_gram_bound_of_kernel_majorant {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (G : ι → ι → ℂ) (K : ι → ι → ℝ) (M : ℝ)
    (hmajor : ∀ i∈S, ∀ j∈S, ‖G i j‖≤K i j)
    (hsym : ∀ i∈S, ∀ j∈S, K i j=K j i)
    (hrow : ∀ i∈S, (∑ j∈S,K i j)≤M) :
    ‖∑ i∈S,∑ j∈S,a i*conj (a j)*G i j‖≤
      M*(∑ i∈S,‖a i‖^2) := by
  calc
    _≤∑ i∈S,‖∑ j∈S,a i*conj (a j)*G i j‖ := norm_sum_le _ _
    _≤∑ i∈S,∑ j∈S,‖a i*conj (a j)*G i j‖ :=
      Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _=∑ i∈S,∑ j∈S,‖a i‖*‖a j‖*‖G i j‖ := by
      simp only [norm_mul,Complex.norm_conj]
    _≤∑ i∈S,∑ j∈S,‖a i‖*‖a j‖*K i j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hmajor i hi j hj) (by positivity)
    _≤_ := finite_symmetric_row_bound S (fun i => ‖a i‖) K M
      (fun i hi j hj => (norm_nonneg _).trans (hmajor i hi j hj)) hsym hrow

end AttackOnCollatz.SpectralGram
