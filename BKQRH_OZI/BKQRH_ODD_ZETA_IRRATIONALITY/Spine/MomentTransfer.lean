import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePairs

/-!
# Transfer a uniform kernel estimate to finite prime averages

The constant term passes unchanged through the normalized average. Each
nonconstant Fourier coefficient is multiplied by the squared modulus of
one prime moment. Nonnegative weights keep the error at most ε.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace BKQ

def momentSq (k j X : ℕ) (l : ℤ) : ℂ :=
  primeMoment k j X l * conj (primeMoment k j X l)

private def pairEval (k j X : ℕ) : (ℝ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
    (primeWeight k p : ℂ) * (primeWeight k q : ℂ) *
      f (primePhase k p - primePhase k q)) / (pairMass k j X : ℂ) ^ 2
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← mul_div_assoc]
    apply congrArg (fun z : ℂ => z / (pairMass k j X : ℂ) ^ 2)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring

private theorem pairEval_const (k j X : ℕ) (hm : 0 < pairMass k j X) (c : ℂ) :
    pairEval k j X (fun _ => c) = c := by
  have hm' : (pairMass k j X : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsq : (∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
      (primeWeight k p : ℂ) * (primeWeight k q : ℂ)) = (pairMass k j X : ℂ) ^ 2 := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
      using congrArg Complex.ofReal (pairMass_square k j X)
  change (∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
    (primeWeight k p : ℂ) * (primeWeight k q : ℂ) * c) / (pairMass k j X : ℂ) ^ 2 = c
  apply (div_eq_iff (pow_ne_zero 2 hm')).mpr
  rw [mul_comm c, ← hsq]
  simp only [Finset.sum_mul]

private theorem pairEval_kernel (k n j X : ℕ) :
    pairEval k j X (fun x => (pairKernel n x : ℂ)) = (pairAverage k n j X : ℂ) := by
  unfold pairAverage
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] <;> rfl

private theorem pairEval_poly (k j X : ℕ) (hm : 0 < pairMass k j X)
    (c : ℂ) (S : Finset ℤ) (a : ℤ → ℂ) :
    pairEval k j X ((fun _ : ℝ => c) + ∑ l ∈ S, a l • phaseChar l) =
      c + ∑ l ∈ S, a l * momentSq k j X l := by
  rw [map_add, pairEval_const k j X hm, map_sum]
  apply congrArg (fun z : ℂ => c + z)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg (fun z : ℂ => a l * z) (pairMoment_factor k j X l)

private theorem pairEval_bound (k j X : ℕ) (hm : 0 < pairMass k j X)
    (f : ℝ → ℂ) {ε : ℝ} (hf : ∀ x : ℝ, ‖f x‖ ≤ ε) :
    ‖pairEval k j X f‖ ≤ ε := by
  change ‖(∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
    (primeWeight k p : ℂ) * (primeWeight k q : ℂ) *
      f (primePhase k p - primePhase k q)) / (pairMass k j X : ℂ) ^ 2‖ ≤ ε
  rw [norm_div, norm_pow, Complex.norm_of_nonneg hm.le]
  apply (div_le_iff₀ (pow_pos hm 2)).mpr
  rw [mul_comm ε, ← pairMass_square]
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (primeWeight_nonneg k p),
    Complex.norm_of_nonneg (primeWeight_nonneg k q)]
  exact mul_le_mul_of_nonneg_left (hf _)
    (mul_nonneg (primeWeight_nonneg k p) (primeWeight_nonneg k q))

/-- Every finite trigonometric approximation with the prescribed constant
term gives the same error bound for each positive-mass cutoff. -/
theorem transfer_error (k n j X : ℕ) (hm : 0 < pairMass k j X)
    (S : Finset ℤ) (a : ℤ → ℂ) {ε : ℝ}
    (ha : ∀ x : ℝ, ‖(pairKernel n x : ℂ) -
      (1 / ((n : ℂ) + 1) + ∑ l ∈ S, a l * phaseChar l x)‖ ≤ ε) :
    ‖(pairAverage k n j X : ℂ) -
      (1 / ((n : ℂ) + 1) + ∑ l ∈ S, a l * momentSq k j X l)‖ ≤ ε := by
  rw [← pairEval_kernel, ← pairEval_poly k j X hm _ S a, ← map_sub]
  apply pairEval_bound k j X hm
  intro x
  simpa only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using ha x

end BKQ

end
