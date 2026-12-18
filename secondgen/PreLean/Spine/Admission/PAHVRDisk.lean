import PreLean.Spine.Admission.PAHVRSeparation

/-!
# Uniform error control for the original GP transform

On each closed subdisk the coordinate transforms have summable majorants.
Their sum bounds the pairing with any finite vector in the sup norm.
-/

noncomputable section

namespace Secondgen.Admission

open Secondgen.Foundations

/-- The original, unweighted-by-Mangoldt transform of a single coordinate. -/
def pTransformJet (z : ℂ) (i : Index) : ℂ :=
  A6.atomicTransform (pAtoms {i} (MvPolynomial.X i)) z

theorem pTransform_eq_pairing (I : Finset Index) (p : Poly) (z : ℂ) (hz : ‖z‖ < 1) :
    A6.atomicTransform (pAtoms I p) z = PFunctional I p (pTransformJet z) := by
  have hs : HasSum (fun n => beta I p n / (1 - z * (point n : ℂ)))
      (PFunctional I p (pTransformJet z)) := by
    simp only [beta, Finset.sum_div, PFunctional]
    apply hasSum_sum
    intro i _
    have hi := (summable_norm_iff.mp
      (A6.transform_norm_summable (pAtoms {i} (MvPolynomial.X i)) z hz)).hasSum
    refine (hi.mul_left (gradient p i)).congr_fun ?_
    intro n
    simp only [pAtoms, beta, Finset.sum_singleton, gradient, MvPolynomial.pderiv_X_self,
      map_one, one_mul, mul_div_assoc]
  exact hs.tsum_eq

theorem exists_pTransform_bound (I : Finset Index) (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ v : I → ℂ,
      ‖∑ i : I, v i * pTransformJet z i‖ ≤ K * ‖v‖ := by
  let μ (i : I) := pAtoms {i.1} (MvPolynomial.X i.1)
  let B (i : I) := ∑' n : ℕ, ‖(μ i).weight n‖ / (1 - ρ)
  have hB (i : I) : 0 ≤ B i :=
    tsum_nonneg fun n => div_nonneg (norm_nonneg _) (sub_nonneg.mpr hr.le)
  refine ⟨∑ i : I, B i, Finset.sum_nonneg (fun i _ => hB i), ?_⟩
  intro z hz v
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hb : ‖pTransformJet z i‖ ≤ B i :=
    tsum_of_norm_bounded
      (f := fun n => (μ i).weight n / (1 - z * ((μ i).location n : ℂ)))
      ((μ i).weight_summable.div_const (1 - ρ)).hasSum
      (A6.atomic_term_majorant (μ i) ρ z hρ hr hz)
  rw [norm_mul, mul_comm ‖v i‖]
  exact mul_le_mul hb (norm_le_pi_norm v i) (norm_nonneg _) (hB i)

end Secondgen.Admission
