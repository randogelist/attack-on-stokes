import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NormNum

/-! Convert a Euclidean operator norm estimate to a comparison of Hermitian
matrices. The order here is the positive semidefinite order. -/

noncomputable section
namespace FrontierWitness
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder CStarAlgebra

/-- In the matrix algebra the real scalar map multiplies the identity. -/
def Loewner16 (A : Matrix (Fin 16) (Fin 16) ℂ) : Prop :=
  algebraMap ℝ (Matrix (Fin 16) (Fin 16) ℂ) (997 / 1000) ≤ Aᴴ * A ∧
    Aᴴ * A ≤ algebraMap ℝ (Matrix (Fin 16) (Fin 16) ℂ) (1003 / 1000)

private theorem upper_from_norm {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] [Nontrivial R] {E : R} (hE : IsSelfAdjoint E)
    (h : ‖E‖ ≤ 3 / 1000) : E ≤ algebraMap ℝ R (3 / 1000) := by
  refine le_algebraMap_of_spectrum_le (R := ℝ) (p := IsSelfAdjoint)
    (a := E) (r := 3 / 1000) ?_ hE
  intro r hr
  exact (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans h)

/-- Apply the spectral norm bound on both sides of the identity. -/
theorem loewner_of_norm (A : Matrix (Fin 16) (Fin 16) ℂ)
    (h : ‖Aᴴ * A - 1‖ ≤ 3 / 1000) : Loewner16 A := by
  have hE : IsSelfAdjoint (Aᴴ * A - 1) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (IsSelfAdjoint.star_mul_self A).sub (IsSelfAdjoint.one _)
  constructor
  · have hlo := upper_from_norm hE.neg (by rw [norm_neg]; exact h)
    rw [neg_sub] at hlo
    rw [show (997 : ℝ) / 1000 = 1 - 3 / 1000 by norm_num, map_sub, map_one,
      sub_le_iff_le_add, add_comm]
    exact sub_le_iff_le_add.mp hlo
  · rw [show (1003 : ℝ) / 1000 = 3 / 1000 + 1 by norm_num, map_add, map_one]
    exact sub_le_iff_le_add.mp (upper_from_norm hE h)

end FrontierWitness
end
