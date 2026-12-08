import Mathlib
import OddZetaSOLOBOLOAX_uncompiled

/-!
# TRANS_34 — finite Pearson-window arithmetic/analytic skeleton [UNCOMPILED]

The selected object is an actual minor of a rational affine matrix pencil.
The source-specific work instantiates the pencil, selected row/column sets,
admissible range, primitive clearing factors, and the analytic bound.

The interface follows the determinant method's quantifier pattern:
* nonvanishing supplies SOME admissible determinant;
* arithmetic integrality holds for EVERY admissible determinant under the
  rationality hypothesis;
* analytic smallness holds for EVERY admissible determinant.

Thus the same existentially selected nonzero determinant is also small.
No irrationality or determinant-decay theorem is postulated as a global axiom.
-/

noncomputable section
open scoped BigOperators

namespace ZetaOdd.Pearson

open ZetaOdd.SOLOBOLO

/-- Every coordinate of a real finite window is rational. -/
def AllRational {K : ℕ} (z : Fin K → ℝ) : Prop :=
  ∀ i, ∃ q : ℚ, z i = (q : ℝ)

/-- A sequence of rational affine matrix pencils. -/
structure PearsonMatrixSequence (K : ℕ) where
  ambientDim : ℕ → ℕ
  minorDim : ℕ → ℕ
  constant : ∀ n, Matrix (Fin (ambientDim n)) (Fin (ambientDim n)) ℚ
  coefficient : ∀ n, Fin K →
    Matrix (Fin (ambientDim n)) (Fin (ambientDim n)) ℚ
  rows : ∀ n, Fin (minorDim n) → Fin (ambientDim n)
  cols : ∀ n, Fin (minorDim n) → Fin (ambientDim n)

/-- Evaluate the rational affine pencil at a real window vector. -/
def evalMatrix {K : ℕ} (S : PearsonMatrixSequence K)
    (n : ℕ) (z : Fin K → ℝ) :
    Matrix (Fin (S.ambientDim n)) (Fin (S.ambientDim n)) ℝ :=
  fun i j =>
    (S.constant n i j : ℝ) +
      ∑ k : Fin K, z k * (S.coefficient n k i j : ℝ)

/-- The selected square submatrix. -/
def selectedSubmatrix {K : ℕ} (S : PearsonMatrixSequence K)
    (n : ℕ) (z : Fin K → ℝ) :
    Matrix (Fin (S.minorDim n)) (Fin (S.minorDim n)) ℝ :=
  fun i j => evalMatrix S n z (S.rows n i) (S.cols n j)

/-- The selected Pearson minor is its actual matrix determinant. -/
def selectedMinor {K : ℕ} (S : PearsonMatrixSequence K)
    (n : ℕ) (z : Fin K → ℝ) : ℝ :=
  (selectedSubmatrix S n z).det

/-- Positive rational normalization factor applied to the selected minor. -/
def clearedMinorValue {K : ℕ} (S : PearsonMatrixSequence K)
    (D : ℕ → ℚ) (n : ℕ) (z : Fin K → ℝ) : ℝ :=
  (D n : ℝ) * selectedMinor S n z

/--
Finite-window Pearson provider.

The nonvanishing field is existential: at least one determinant in the
admissible range is nonzero. Integer normalization applies to every
admissible determinant under joint rationality. Analytic smallness applies
to every admissible determinant. This matches the determinant proof's
quantifier pattern.
-/
structure PearsonWindowProvider (K : ℕ) (z : Fin K → ℝ) where
  pencil : PearsonMatrixSequence K
  admissible : ℕ → Prop
  clearingFactor : ℕ → ℚ
  clearingFactor_pos : ∀ n, 0 < clearingFactor n
  nonzero_admissible_exists :
    ∃ n, admissible n ∧ selectedMinor pencil n z ≠ 0
  integer_normalization :
    AllRational z →
      ∀ n, admissible n →
        ∃ m : ℤ, clearedMinorValue pencil clearingFactor n z = (m : ℝ)
  analytic_small_all_admissible :
    ∀ n, admissible n →
      |clearedMinorValue pencil clearingFactor n z| < 1

/-- A nonzero integer has real absolute value at least one. -/
theorem int_cast_abs_ge_one {m : ℤ} (hm : m ≠ 0) :
    (1 : ℝ) ≤ |(m : ℝ)| := by
  by_cases hnonneg : 0 ≤ m
  · have hInt : (1 : ℤ) ≤ m := by omega
    have hReal : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnonneg
    rw [abs_of_nonneg hReal]
    exact_mod_cast hInt
  · have hNeg : m < 0 := by omega
    have hReal : (m : ℝ) < 0 := by exact_mod_cast hNeg
    have hInt : (1 : ℤ) ≤ -m := by omega
    rw [abs_of_neg hReal]
    exact_mod_cast hInt

/-- Under joint rationality, a nonzero admissible minor clears to a nonzero integer. -/
theorem nonzero_admissible_minor_is_nonzero_integer
    {K : ℕ} {z : Fin K → ℝ}
    (P : PearsonWindowProvider K z)
    (hRat : AllRational z) :
    ∃ (n : ℕ) (m : ℤ), P.admissible n ∧
      clearedMinorValue P.pencil P.clearingFactor n z = (m : ℝ) ∧ m ≠ 0 := by
  obtain ⟨n, hn, hminor⟩ := P.nonzero_admissible_exists
  obtain ⟨m, hm⟩ := P.integer_normalization hRat n hn
  have hFactor : (P.clearingFactor n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (P.clearingFactor_pos n))
  have hValue :
      clearedMinorValue P.pencil P.clearingFactor n z ≠ 0 := by
    unfold clearedMinorValue
    exact mul_ne_zero hFactor hminor
  have hmne : m ≠ 0 := by
    intro hm0
    apply hValue
    rw [hm, hm0]
    simp
  exact ⟨n, m, hn, hm, hmne⟩

/-- The selected nonzero integer gives the arithmetic lower bound. -/
theorem selected_nonzero_minor_lower_bound
    {K : ℕ} {z : Fin K → ℝ}
    (P : PearsonWindowProvider K z)
    (hRat : AllRational z) :
    ∃ n, P.admissible n ∧
      1 ≤ |clearedMinorValue P.pencil P.clearingFactor n z| := by
  obtain ⟨n, m, hn, hm, hmne⟩ :=
    nonzero_admissible_minor_is_nonzero_integer P hRat
  refine ⟨n, hn, ?_⟩
  calc
    1 ≤ |(m : ℝ)| := int_cast_abs_ge_one hmne
    _ = |clearedMinorValue P.pencil P.clearingFactor n z| := by rw [← hm]

/-- Joint rationality contradicts nonvanishing, integrality, and uniform smallness. -/
theorem joint_rationality_excluded
    {K : ℕ} {z : Fin K → ℝ}
    (P : PearsonWindowProvider K z) :
    ¬ AllRational z := by
  intro hRat
  obtain ⟨n, hn, hLarge⟩ := selected_nonzero_minor_lower_bound P hRat
  have hSmall := P.analytic_small_all_admissible n hn
  exact (not_lt_of_ge hLarge) hSmall

/-- A certified window contains at least one irrational coordinate. -/
theorem exists_irrational_coordinate
    {K : ℕ} {z : Fin K → ℝ}
    (P : PearsonWindowProvider K z) :
    ∃ i, ∀ q : ℚ, z i ≠ (q : ℝ) := by
  classical
  by_contra hExists
  apply joint_rationality_excluded P
  intro i
  by_contra hRat
  apply hExists
  refine ⟨i, ?_⟩
  intro q hEq
  apply hRat
  exact ⟨q, hEq⟩

end ZetaOdd.Pearson
