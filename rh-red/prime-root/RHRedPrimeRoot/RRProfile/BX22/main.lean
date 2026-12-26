import RHRedPrimeRoot.RRProfile.BX22.Spine.Extraction

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX22

open scoped Matrix

/-- Equation (37) for an infinite family with summable input moments. -/
theorem summable_spectral_extraction {ι : Type*} (t w v : ι → ℂ)
    (hv : ∀ i, v i ≠ 0)
    (hw : ∀ i, 2 * w i - 1 = (v i + (v i)⁻¹) / 2)
    (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : IsUnit U.det)
    (ha : ∀ j : Fin (n + 1), Summable fun i => t i * w i ^ j.val)
    (A : Fin (n + 1) → ℂ)
    (hmix : ∀ k, A k = ∑ j, (U j k : ℂ) * ∑' i, t i * w i ^ j.val) :
    ∑ k, ((U⁻¹ *ᵥ coeffColumn n) k : ℂ) * A k =
      ∑' i, t i * ((v i) ^ n + ((v i)⁻¹) ^ n) / 2 := by
  rw [cancel_mixing U hU (coeffColumn n)
    (fun j => ∑' i, t i * w i ^ j.val) A hmix]
  let F : Fin (n + 1) → ι → ℂ := fun j i =>
    (coeffColumn n j : ℂ) * (t i * w i ^ j.val)
  have hs : ∀ j ∈ Finset.univ, Summable (F j) := by
    intro j _
    exact (ha j).mul_left (coeffColumn n j : ℂ)
  calc
    _ = ∑ j : Fin (n + 1), ∑' i, F j i := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact ((ha j).tsum_mul_left (coeffColumn n j : ℂ)).symm
    _ = ∑' i, ∑ j : Fin (n + 1), F j i := (Summable.tsum_finsetSum (f := F) hs).symm
    _ = _ := by
      refine tsum_congr ?_
      intro i
      calc
        _ = t i * (∑ j : Fin (n + 1), (coeffColumn n j : ℂ) * w i ^ j.val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          dsimp only [F]
          ring
        _ = _ := by
          rw [coeffColumn_eval, ← cheb_fold (w i) (v i) (hv i) (hw i) n]
          ring

#print axioms cheb_fold
#print axioms spectral_extraction
#print axioms summable_spectral_extraction
#print axioms sharp_absolute_error

end RHRedPrimeRoot.RRProfile.BX22
