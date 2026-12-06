import OddZetaConditional.OddZetaEulerHankel
import OddZetaConditional.UniformAdjacentAdmission
import OddZetaConditional.PositiveQuadraticMinimum
import OddZetaConditional.PositiveRankOneDeterminant

/-!
# Finite Gram structure for every canonical odd Euler--Hankel family

The two Gram facts below identify the literal canonical rational pencil
with a positive definite real rank-one pencil. The determinant root is
the actual odd-zeta value minus the attained normalized Gram minimum.
Contraction of every Gram energy then contracts that minimum by one half.

This module supplies the finite-dimensional part of the all-odd route.
The separate analytic construction proves the two Gram facts from the
actual Euler moments. No conjecture or research axiom is imported here.

PREPARED_SOURCE: static source preparation only; no local Lean execution.
The reused finite-matrix interfaces were read at attack-on-stokes commit
af63fd95bc25f2a60e8d3f94f9624e389ea974f0.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix

namespace AttackOnZeta.OddZetaEulerStructure

open OddZetaEulerHankel

/-- Error of the actual finite Euler lower endpoint at weight 2*k+1. -/
def eulerError (k J : ℕ) : ℝ :=
  oddZeta k - (OddZetaEulerHankel.eulerLower k J : ℝ)

/-- Error of the literal canonical rational determinant root. -/
def rootError (k J n : ℕ) : ℝ :=
  oddZeta k - (OddZetaEulerHankel.hankelRoot k J n : ℝ)

/-- The polynomial coordinate space is independent of the odd weight. -/
abbrev polynomialValue (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ) : ℝ :=
  Zeta7EulerHankel.polynomialValue n a y

abbrev Normalized (n : ℕ) (a : Fin (n + 1) → ℝ) : Prop :=
  Zeta7EulerHankel.Normalized n a

def errorGram (k J n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => eulerError k (J + i.val + j.val)

def gramEnergy (k J n : ℕ) (a : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    a i * errorGram k J n i j * a j

/-- The precise finite Gram conclusions needed from the actual moments. -/
structure GramProviders (k : ℕ) : Prop where
  gram_pos : ∀ (J n : ℕ) (a : Fin (n + 1) → ℝ),
    a ≠ 0 → 0 < gramEnergy k J n a
  half_contraction : ∀ (J n : ℕ) (a : Fin (n + 1) → ℝ),
    gramEnergy k (J + 1) n a ≤ gramEnergy k J n a / 2

def onesVector (n : ℕ) : Fin (n + 1) → ℝ := fun _ => 1

theorem onesVector_ne_zero (n : ℕ) : onesVector n ≠ 0 := by
  intro h
  have hi := congrFun h (0 : Fin (n + 1))
  norm_num [onesVector] at hi

theorem onesVector_dotProduct (n : ℕ) (a : Fin (n + 1) → ℝ) :
    onesVector n ⬝ᵥ a = ∑ i : Fin (n + 1), a i := by
  simp [onesVector, dotProduct]

theorem normalized_iff_dotProduct (n : ℕ) (a : Fin (n + 1) → ℝ) :
    Normalized n a ↔ onesVector n ⬝ᵥ a = 1 := by
  rw [onesVector_dotProduct]
  rfl

theorem gramEnergy_dotProduct (k J n : ℕ) (a : Fin (n + 1) → ℝ) :
    gramEnergy k J n a = a ⬝ᵥ (errorGram k J n *ᵥ a) := by
  simp only [gramEnergy, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem errorGram_isHermitian (k J n : ℕ) :
    (errorGram k J n).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change star (eulerError k (J + j.val + i.val)) =
    eulerError k (J + i.val + j.val)
  rw [star_trivial]
  congr 1 <;> omega

theorem errorGram_posDef (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    (errorGram k J n).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨errorGram_isHermitian k J n, ?_⟩
  intro a ha
  have h := G.gram_pos J n a ha
  rw [gramEnergy_dotProduct] at h
  simpa only [star_trivial] using h

def gramInverseMass (k J n : ℕ) : ℝ :=
  PositiveQuadraticMinimum.inverseMass (errorGram k J n) (onesVector n)

theorem gramInverseMass_pos (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    0 < gramInverseMass k J n := by
  exact PositiveQuadraticMinimum.inverseMass_pos
    (errorGram_posDef k G J n) (onesVector_ne_zero n)

/-- Exact real readout of the canonical rational rank-one pencil. -/
theorem pencil_cast_rankOne (k J n : ℕ) (X : ℚ) :
    (pencil k J n X).map (fun q : ℚ => (q : ℝ)) =
      fun i j => errorGram k J n i j +
        ((X : ℝ) - oddZeta k) * onesVector n i * onesVector n j := by
  ext i j
  change ((X - eulerLower k (J + i.val + j.val) : ℚ) : ℝ) =
    eulerError k (J + i.val + j.val) + ((X : ℝ) - oddZeta k) * 1 * 1
  rw [Rat.cast_sub]
  unfold eulerError
  ring

theorem pencilDet_cast_formula
    (k : ℕ) (G : GramProviders k) (J n : ℕ) (X : ℚ) :
    (pencilDet k J n X : ℝ) =
      (errorGram k J n).det *
        (1 + ((X : ℝ) - oddZeta k) * gramInverseMass k J n) := by
  unfold pencilDet
  rw [Rat.cast_det, pencil_cast_rankOne]
  simpa only [gramInverseMass, PositiveQuadraticMinimum.inverseMass] using
    PositiveRankOneDeterminant.det_rankOne_shift
      (errorGram k J n) (errorGram_posDef k G J n)
      (onesVector n) ((X : ℝ) - oddZeta k)

theorem pencilSlope_cast_formula
    (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    (pencilSlope k J n : ℝ) =
      (errorGram k J n).det * gramInverseMass k J n := by
  simp only [pencilSlope, Rat.cast_sub]
  rw [pencilDet_cast_formula k G J n 1, pencilDet_cast_formula k G J n 0]
  norm_num only [Rat.cast_one, Rat.cast_zero]
  ring

theorem pencilDet_affine
    (k : ℕ) (G : GramProviders k) (J n : ℕ) (X : ℚ) :
    pencilDet k J n X = pencilDet k J n 0 + pencilSlope k J n * X := by
  have h : (pencilDet k J n X : ℝ) =
      (pencilDet k J n 0 : ℝ) + (pencilSlope k J n : ℝ) * (X : ℝ) := by
    rw [pencilDet_cast_formula k G J n X, pencilDet_cast_formula k G J n 0,
      pencilSlope_cast_formula k G J n]
    norm_num only [Rat.cast_zero]
    ring
  exact_mod_cast h

theorem pencilSlope_pos (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    0 < pencilSlope k J n := by
  have h : 0 < (pencilSlope k J n : ℝ) := by
    rw [pencilSlope_cast_formula k G J n]
    simpa only [gramInverseMass, PositiveQuadraticMinimum.inverseMass] using
      PositiveRankOneDeterminant.rankOne_slope_pos
        (errorGram k J n) (errorGram_posDef k G J n)
        (onesVector n) (onesVector_ne_zero n)
  exact_mod_cast h

/-- Positive slope makes the total rational quotient the actual pencil root. -/
theorem hankelRoot_is_root (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    pencilDet k J n (hankelRoot k J n) = 0 := by
  rw [pencilDet_affine k G J n (hankelRoot k J n)]
  unfold hankelRoot
  have hs : pencilSlope k J n ≠ 0 := (pencilSlope_pos k G J n).ne'
  field_simp [hs] <;> ring

theorem hankelRoot_cast_formula (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    (hankelRoot k J n : ℝ) = oddZeta k - 1 / gramInverseMass k J n := by
  have hd : (errorGram k J n).det ≠ 0 := (errorGram_posDef k G J n).det_pos.ne'
  have hm : gramInverseMass k J n ≠ 0 := (gramInverseMass_pos k G J n).ne'
  simp only [hankelRoot, Rat.cast_div, Rat.cast_neg]
  rw [pencilDet_cast_formula k G J n 0, pencilSlope_cast_formula k G J n]
  norm_num only [Rat.cast_zero]
  field_simp [hd, hm] <;> ring

theorem rootError_eq_reciprocal (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    rootError k J n = 1 / gramInverseMass k J n := by
  unfold rootError
  rw [hankelRoot_cast_formula k G J n]
  ring

theorem rootError_pos (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    0 < rootError k J n := by
  rw [rootError_eq_reciprocal k G J n]
  exact one_div_pos.mpr (gramInverseMass_pos k G J n)

theorem rootError_le_gramEnergy
    (k : ℕ) (G : GramProviders k) (J n : ℕ)
    (a : Fin (n + 1) → ℝ) (ha : Normalized n a) :
    rootError k J n ≤ gramEnergy k J n a := by
  rw [rootError_eq_reciprocal k G J n, gramEnergy_dotProduct]
  exact PositiveQuadraticMinimum.normalized_minimum_lower
    (errorGram_posDef k G J n) (onesVector_ne_zero n) a
    ((normalized_iff_dotProduct n a).mp ha)

theorem rootError_attained (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    ∃ a : Fin (n + 1) → ℝ,
      Normalized n a ∧ rootError k J n = gramEnergy k J n a := by
  obtain ⟨a, ha, heq⟩ := PositiveQuadraticMinimum.normalized_minimum_attained
    (errorGram_posDef k G J n) (onesVector_ne_zero n)
  refine ⟨a, (normalized_iff_dotProduct n a).mpr ha, ?_⟩
  rw [rootError_eq_reciprocal k G J n, gramEnergy_dotProduct]
  exact heq.symm

/-- A minimizer at shift J is an admissible trial vector at shift J+1. -/
theorem rootError_half_contraction
    (k : ℕ) (G : GramProviders k) (J n : ℕ) :
    rootError k (J + 1) n ≤ rootError k J n / 2 := by
  obtain ⟨a, ha, heq⟩ := rootError_attained k G J n
  calc
    rootError k (J + 1) n ≤ gramEnergy k (J + 1) n a :=
      rootError_le_gramEnergy k G (J + 1) n a ha
    _ ≤ gramEnergy k J n a / 2 := G.half_contraction J n a
    _ = rootError k J n / 2 := by rw [heq]

/-- Generic adjacent-admission receiver input for the literal canonical roots. -/
theorem positiveErrors_of_gramProviders (k : ℕ) (G : GramProviders k) :
    UniformAdjacentAdmission.PositiveErrors
      (oddZeta k) (OddZetaEulerHankel.hankelRoot k) := by
  intro J n
  change 0 < rootError k J n
  exact rootError_pos k G J n

/-- Generic adjacent-admission contraction for the literal canonical roots. -/
theorem halfContraction_of_gramProviders (k : ℕ) (G : GramProviders k) :
    UniformAdjacentAdmission.HalfContraction
      (oddZeta k) (OddZetaEulerHankel.hankelRoot k) := by
  intro J n
  change rootError k (J + 1) n ≤ rootError k J n / 2
  exact rootError_half_contraction k G J n

end AttackOnZeta.OddZetaEulerStructure

end
