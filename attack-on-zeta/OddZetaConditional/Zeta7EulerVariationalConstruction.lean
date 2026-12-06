import OddZetaConditional.Zeta7EulerMomentConstruction
import OddZetaConditional.PositiveQuadraticMinimum
import OddZetaConditional.PositiveRankOneDeterminant

/-!
# Constructing the actual Euler--Hankel determinant and minimum bridge

The actual positive Euler moment model supplies positive definite error
Gram matrices. The generic positive quadratic minimum and rank-one
determinant identities identify the same rational pencil, its positive
slope, its selected rational root and its attained normalized minimum.

No research axiom is introduced. Native evidence must match the published
source revision and the assigned work-check target.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix

namespace AttackOnZeta.Zeta7EulerVariationalConstruction

open Zeta7EulerHankel Zeta7EulerMomentConstruction

/-- The normalization vector for the actual finite coefficient space. -/
def onesVector (m : ℕ) : Fin (m + 1) → ℝ := fun _ => 1

theorem onesVector_ne_zero (m : ℕ) : onesVector m ≠ 0 := by
  intro h
  have hi := congrFun h (0 : Fin (m + 1))
  norm_num [onesVector] at hi

theorem onesVector_dotProduct (m : ℕ) (a : Fin (m + 1) → ℝ) :
    onesVector m ⬝ᵥ a = ∑ i : Fin (m + 1), a i := by
  simp [onesVector, dotProduct]

theorem normalized_iff_dotProduct (m : ℕ) (a : Fin (m + 1) → ℝ) :
    Normalized m a ↔ onesVector m ⬝ᵥ a = 1 := by
  rw [onesVector_dotProduct]
  rfl

/-- The existing finite double sum is the standard matrix quadratic form. -/
theorem gramEnergy_dotProduct (J m : ℕ) (a : Fin (m + 1) → ℝ) :
    gramEnergy J m a = a ⬝ᵥ (errorGram J m *ᵥ a) := by
  simp only [gramEnergy, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem errorGram_isHermitian (J m : ℕ) :
    (errorGram J m).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change star (eulerError (J + j.val + i.val)) =
    eulerError (J + i.val + j.val)
  rw [star_trivial]
  congr 1 <;> omega

/-- Strict Gram positivity from the actual moment contract gives PosDef. -/
theorem errorGram_posDef (M : EulerMomentModel) (J m : ℕ) :
    (errorGram J m).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨errorGram_isHermitian J m, ?_⟩
  intro a ha
  have h := M.strict_energy J m a ha
  rw [gramEnergy_dotProduct] at h
  simpa only [star_trivial] using h

/-- Positive inverse mass of the normalization vector. -/
def gramInverseMass (J m : ℕ) : ℝ :=
  PositiveQuadraticMinimum.inverseMass (errorGram J m) (onesVector m)

theorem gramInverseMass_pos (M : EulerMomentModel) (J m : ℕ) :
    0 < gramInverseMass J m := by
  exact PositiveQuadraticMinimum.inverseMass_pos
    (errorGram_posDef M J m) (onesVector_ne_zero m)

/-- Rational-to-real readout of the actual rank-one determinant pencil. -/
theorem pencil_cast_rankOne (J m : ℕ) (X : ℚ) :
    (pencil J m X).map (fun q : ℚ => (q : ℝ)) =
      fun i j => errorGram J m i j +
        ((X : ℝ) - oddZeta 3) * onesVector m i * onesVector m j := by
  ext i j
  change ((X - eulerLower (J + i.val + j.val) : ℚ) : ℝ) =
    eulerError (J + i.val + j.val) + ((X : ℝ) - oddZeta 3) * 1 * 1
  rw [Rat.cast_sub]
  unfold eulerError
  ring

/-- The rational determinant has the exact real rank-one formula. -/
theorem pencilDet_cast_formula (M : EulerMomentModel) (J m : ℕ) (X : ℚ) :
    (pencilDet J m X : ℝ) =
      (errorGram J m).det *
        (1 + ((X : ℝ) - oddZeta 3) * gramInverseMass J m) := by
  unfold pencilDet
  rw [Rat.cast_det, pencil_cast_rankOne]
  simpa only [gramInverseMass, PositiveQuadraticMinimum.inverseMass] using
    PositiveRankOneDeterminant.det_rankOne_shift
      (errorGram J m) (errorGram_posDef M J m)
      (onesVector m) ((X : ℝ) - oddZeta 3)

theorem pencilSlope_cast_formula (M : EulerMomentModel) (J m : ℕ) :
    (pencilSlope J m : ℝ) =
      (errorGram J m).det * gramInverseMass J m := by
  simp only [pencilSlope, Rat.cast_sub]
  rw [pencilDet_cast_formula M J m 1, pencilDet_cast_formula M J m 0]
  norm_num only [Rat.cast_one, Rat.cast_zero]
  ring

/-- The actual rational pencil is affine at every rational argument. -/
theorem pencilDet_affine (M : EulerMomentModel) (J m : ℕ) (X : ℚ) :
    pencilDet J m X = pencilDet J m 0 + pencilSlope J m * X := by
  have h : (pencilDet J m X : ℝ) =
      (pencilDet J m 0 : ℝ) + (pencilSlope J m : ℝ) * (X : ℝ) := by
    rw [pencilDet_cast_formula M J m X, pencilDet_cast_formula M J m 0,
      pencilSlope_cast_formula M J m]
    norm_num only [Rat.cast_zero]
    ring
  exact_mod_cast h

theorem pencilSlope_pos (M : EulerMomentModel) (J m : ℕ) :
    0 < pencilSlope J m := by
  have h : 0 < (pencilSlope J m : ℝ) := by
    rw [pencilSlope_cast_formula M J m]
    simpa only [gramInverseMass, PositiveQuadraticMinimum.inverseMass] using
      PositiveRankOneDeterminant.rankOne_slope_pos
        (errorGram J m) (errorGram_posDef M J m)
        (onesVector m) (onesVector_ne_zero m)
  exact_mod_cast h

/-- The selected rational root is the actual target minus the reciprocal mass. -/
theorem hankelRoot_cast_formula (M : EulerMomentModel) (J m : ℕ) :
    (hankelRoot J m : ℝ) = oddZeta 3 - 1 / gramInverseMass J m := by
  have hd : (errorGram J m).det ≠ 0 := (errorGram_posDef M J m).det_pos.ne'
  have hk : gramInverseMass J m ≠ 0 := (gramInverseMass_pos M J m).ne'
  simp only [hankelRoot, Rat.cast_div, Rat.cast_neg]
  rw [pencilDet_cast_formula M J m 0, pencilSlope_cast_formula M J m]
  norm_num only [Rat.cast_zero]
  field_simp [hd, hk] <;> ring

theorem rootError_eq_reciprocal (M : EulerMomentModel) (J m : ℕ) :
    rootError J m = 1 / gramInverseMass J m := by
  unfold rootError
  rw [hankelRoot_cast_formula M J m]
  ring

theorem rootError_pos (M : EulerMomentModel) (J m : ℕ) :
    0 < rootError J m := by
  rw [rootError_eq_reciprocal M J m]
  exact one_div_pos.mpr (gramInverseMass_pos M J m)

theorem rootError_le_gramEnergy (M : EulerMomentModel)
    (J m : ℕ) (a : Fin (m + 1) → ℝ) (ha : Normalized m a) :
    rootError J m ≤ gramEnergy J m a := by
  rw [rootError_eq_reciprocal M J m, gramEnergy_dotProduct]
  exact PositiveQuadraticMinimum.normalized_minimum_lower
    (errorGram_posDef M J m) (onesVector_ne_zero m) a
    ((normalized_iff_dotProduct m a).mp ha)

theorem rootError_attained (M : EulerMomentModel) (J m : ℕ) :
    ∃ a : Fin (m + 1) → ℝ,
      Normalized m a ∧ rootError J m = gramEnergy J m a := by
  obtain ⟨a, ha, heq⟩ := PositiveQuadraticMinimum.normalized_minimum_attained
    (errorGram_posDef M J m) (onesVector_ne_zero m)
  refine ⟨a, (normalized_iff_dotProduct m a).mpr ha, ?_⟩
  rw [rootError_eq_reciprocal M J m, gramEnergy_dotProduct]
  exact heq.symm

/-- AX02 is an ordinary proved implication from the exact Euler moment model. -/
theorem ZETA7_EULER_MOMENT_TO_VARIATIONAL : MomentToDeterminantBridge := by
  intro M
  exact {
    affine := pencilDet_affine M
    slope_pos := pencilSlope_pos M
    error_pos := rootError_pos M
    lower_bound := rootError_le_gramEnergy M
    attained := rootError_attained M
  }

/-- The actual moment construction supplies the bridge's only input. -/
theorem ZETA7_EULER_HANKEL_VARIATIONAL : EulerHankelVariational :=
  ZETA7_EULER_MOMENT_TO_VARIATIONAL
    ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION

end AttackOnZeta.Zeta7EulerVariationalConstruction

end
