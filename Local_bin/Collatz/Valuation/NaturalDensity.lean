import ConditionalClosure
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open scoped BigOperators
namespace CollatzAV

def prefixCount (f : ℕ → ℝ) (X : ℕ) : ℝ := ∑ i ∈ Finset.range X, f (i + 1)
def weightedCount (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ i ∈ Finset.range X, f (i + 1) / (i + 1 : ℝ)
def abelWeight (i : ℕ) : ℝ := 1 / (i + 1 : ℝ) - 1 / (i + 2 : ℝ)

theorem abelWeight_nonneg (i : ℕ) : 0 ≤ abelWeight i := by
  unfold abelWeight
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by positivity) (by norm_num)

theorem abelWeight_sum (X : ℕ) :
    1 / (X + 1 : ℝ) + ∑ i ∈ Finset.range X, abelWeight i = 1 := by
  have h := Finset.sum_range_sub' (fun i : ℕ => 1 / (i + 1 : ℝ)) X
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_div_one] at h
  simpa [abelWeight, add_assoc, ← add_sub_assoc, one_add_one_eq_two] using
    congrArg (fun r => 1 / (X + 1 : ℝ) + r) h

theorem ABEL_IDENTITY (f : ℕ → ℝ) (X : ℕ) :
    weightedCount f X = prefixCount f X / (X + 1 : ℝ) +
      ∑ i ∈ Finset.range X, prefixCount f (i + 1) * abelWeight i := by
  induction X with
  | zero => simp [weightedCount, prefixCount]
  | succ X ih =>
    have hp : prefixCount f (X + 1) = prefixCount f X + f (X + 1) := by
      simp [prefixCount, Finset.sum_range_succ]
    have hw : weightedCount f (X + 1) = weightedCount f X + f (X + 1) / (X + 1 : ℝ) := by
      simp [weightedCount, Finset.sum_range_succ]
    rw [hw, ih, Finset.sum_range_succ, hp]
    simp only [abelWeight, Nat.cast_add, Nat.cast_one]
    have hx1 : (X : ℝ) + 1 ≠ 0 := by positivity
    have hx2 : (X : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem weightedCount_lower_of_prefix_lower {f : ℕ → ℝ} {K : ℝ}
    (h : ∀ X, -K ≤ prefixCount f X) (X : ℕ) : -K ≤ weightedCount f X := by
  rw [ABEL_IDENTITY]
  calc
    -K = (-K) / (X + 1 : ℝ) + ∑ i ∈ Finset.range X, (-K) * abelWeight i := by
      rw [← Finset.mul_sum, div_eq_mul_inv, ← mul_add, ← one_div, abelWeight_sum, mul_one]
    _ ≤ prefixCount f X / (X + 1 : ℝ) +
        ∑ i ∈ Finset.range X, prefixCount f (i + 1) * abelWeight i := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right (h X) (by positivity)
      · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h (i + 1)) (abelWeight_nonneg i))

theorem WEIGHTED_COUNT_FROM_NATURAL {f : ℕ → ℝ} {d K : ℝ}
    (h : ∀ X : ℕ, d * (X : ℝ) - K ≤ prefixCount f X) (X : ℕ) :
    d * harmonicMass X - K ≤ weightedCount f X := by
  have hp : ∀ X, -K ≤ prefixCount (fun n => f n - d) X := by
    intro X
    have hX := h X
    simp only [prefixCount, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at *
    linarith
  have hw := weightedCount_lower_of_prefix_lower hp X
  have heq : weightedCount (fun n => f n - d) X = weightedCount f X - d * harmonicMass X := by
    simp [weightedCount, harmonicMass, Finset.sum_sub_distrib,
      Finset.mul_sum, div_eq_mul_inv, sub_mul]
  rw [heq] at hw
  linarith

theorem harmonicMass_eq (X : ℕ) : harmonicMass X = (harmonic X : ℝ) := by
  simp [harmonicMass, harmonic, Rat.cast_sum, div_eq_mul_inv]

theorem harmonicMass_eventually_large (R : ℝ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → R ≤ harmonicMass X := by
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (Real.exp R)
  refine ⟨X₀, fun X hX => ?_⟩
  have hlarge : Real.exp R < (X + 1 : ℕ) := by
    have hcast : (X₀ : ℝ) ≤ X := by exact_mod_cast hX
    push_cast
    linarith
  have hlog : R ≤ Real.log (X + 1 : ℕ) := by
    rw [← Real.log_exp R]
    exact Real.log_le_log (Real.exp_pos R) hlarge.le
  exact hlog.trans (by simpa [harmonicMass_eq] using log_add_one_le_harmonic X)

/- Positive lower natural density in its equivalent eventual linear
   counting form. No theorem of the manuscript is imported as an axiom. -/
def MazurNaturalDensityInput : Prop :=
  (∃ n, Bad n) → ∃ d : ℝ, 0 < d ∧ ∃ X₀ : ℕ,
    ∀ X : ℕ, X₀ ≤ X → d * (X : ℝ) ≤ prefixCount badIndicator X

theorem MAZUR_NATURAL_TO_LOG
    (hMazur : MazurNaturalDensityInput) : MazurLogDensityInput := by
  intro hb
  obtain ⟨d, hd, X₀, hcount⟩ := hMazur hb
  let K : ℝ := d * X₀
  have hK : 0 ≤ K := mul_nonneg hd.le (Nat.cast_nonneg _)
  have haffine : ∀ X : ℕ, d * (X : ℝ) - K ≤ prefixCount badIndicator X := by
    intro X
    by_cases hX : X₀ ≤ X
    · have h := hcount X hX
      linarith
    · have hc : 0 ≤ prefixCount badIndicator X := by
        classical
        apply Finset.sum_nonneg
        intro i hi
        simp only [badIndicator]
        split <;> norm_num
      have hcast : (X : ℝ) ≤ X₀ := by exact_mod_cast (show X ≤ X₀ by omega)
      have hm := mul_le_mul_of_nonneg_left hcast hd.le
      dsimp [K]
      linarith
  obtain ⟨Y, hY⟩ := harmonicMass_eventually_large (2 * K / d)
  refine ⟨d / 2, by positivity, Y, fun X hXY hX => ?_⟩
  have hH := harmonicMass_pos hX
  have hlarge : 2 * K ≤ d * harmonicMass X := by
    have h := (div_le_iff₀ hd).mp (hY X hXY)
    nlinarith
  have hw := WEIGHTED_COUNT_FROM_NATURAL haffine X
  change d / 2 ≤ weightedCount badIndicator X / harmonicMass X
  apply (le_div_iff₀ hH).mpr
  nlinarith

theorem FULL_CONDITIONAL_COLLATZ
    (hMazur : MazurNaturalDensityInput)
    (hV : AveragedValuationControl) : CollatzConjecture :=
  CONDITIONAL_COLLATZ (MAZUR_NATURAL_TO_LOG hMazur) hV

end CollatzAV
