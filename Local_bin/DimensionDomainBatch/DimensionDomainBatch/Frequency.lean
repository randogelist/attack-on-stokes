import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Fourier symbols for a rectangular flat torus and its product with one line.
The discrete argument counts cycles across each period. The continuous argument
is an angular frequency, with the factor of `2π` already included. -/

namespace DimensionDomainBatch.Frequency

open scoped BigOperators

/-- Side lengths of a rectangular flat torus. -/
abbrev SideLengths (d : ℕ) := Fin d → {ℓ : ℝ // 0 < ℓ}

/-- The eigenvalue of the positive Laplacian on a rectangular Fourier mode. -/
noncomputable def rectangularSymbol {d : ℕ} (period : SideLengths d) (k : Fin d → ℤ) : ℝ :=
  ∑ j, (2 * Real.pi / (period j : ℝ) * (k j : ℝ)) ^ 2

def unitPeriods (d : ℕ) : SideLengths d := fun _ => ⟨1, zero_lt_one⟩

theorem rectangularSymbol_unit {d : ℕ} (k : Fin d → ℤ) :
    rectangularSymbol (unitPeriods d) k = (2 * Real.pi) ^ 2 * ∑ j, (k j : ℝ) ^ 2 := by
  simp [rectangularSymbol, unitPeriods, mul_pow, Finset.mul_sum]

@[simp] theorem rectangularSymbol_zero {d : ℕ} (period : SideLengths d) :
    rectangularSymbol period 0 = 0 := by
  simp [rectangularSymbol]

/-- Comparison with the unit lattice uses an upper bound for every physical period. -/
theorem rectangularSymbol_lower {d : ℕ} (period : SideLengths d) (k : Fin d → ℤ)
    {L : ℝ} (hL : 0 < L) (hperiod : ∀ j, (period j : ℝ) ≤ L) :
    (2 * Real.pi / L) ^ 2 * ∑ j, (k j : ℝ) ^ 2 ≤ rectangularSymbol period k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hscale : 2 * Real.pi / L ≤ 2 * Real.pi / (period j : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (period j).property (hperiod j)
  have hsquare : (2 * Real.pi / L) ^ 2 ≤ (2 * Real.pi / (period j : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hscale 2
  simpa only [mul_pow] using mul_le_mul_of_nonneg_right hsquare (sq_nonneg (k j : ℝ))

/-- The nonzero lattice spectrum is separated from zero, at every dimension. -/
theorem rectangularSymbol_gap {d : ℕ} (period : SideLengths d) {k : Fin d → ℤ}
    (hk : k ≠ 0) {L : ℝ} (hL : 0 < L) (hperiod : ∀ j, (period j : ℝ) ≤ L) :
    (2 * Real.pi / L) ^ 2 ≤ rectangularSymbol period k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hint : (0 : ℤ) < (k j) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
  have hone : (1 : ℤ) ≤ (k j) ^ 2 := hint
  have hreal : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by exact_mod_cast hone
  have hsum : (1 : ℝ) ≤ ∑ i, (k i : ℝ) ^ 2 :=
    hreal.trans (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  calc
    (2 * Real.pi / L) ^ 2 = (2 * Real.pi / L) ^ 2 * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ _ := rectangularSymbol_lower period k hL hperiod

@[simp] theorem rectangularSymbol_neg {d : ℕ} (period : SideLengths d) (k : Fin d → ℤ) :
    rectangularSymbol period (-k) = rectangularSymbol period k := by
  simp [rectangularSymbol]

/-- A coordinate Fourier mode attains the scale set by its own side length. -/
theorem rectangularSymbol_single {d : ℕ} (period : SideLengths d) (j : Fin d) :
    rectangularSymbol period (Pi.single j (1 : ℤ)) = (2 * Real.pi / (period j : ℝ)) ^ 2 := by
  classical
  unfold rectangularSymbol
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- On nonzero modes this factor compares the inhomogeneous and homogeneous weights. -/
theorem rectangularSymbol_shift_le {d : ℕ} (period : SideLengths d) {k : Fin d → ℤ}
    (hk : k ≠ 0) {L : ℝ} (hL : 0 < L) (hperiod : ∀ j, (period j : ℝ) ≤ L) :
    1 + rectangularSymbol period k ≤
      (1 + ((2 * Real.pi / L) ^ 2)⁻¹) * rectangularSymbol period k := by
  have hgap := rectangularSymbol_gap period hk hL hperiod
  have hpos : 0 < (2 * Real.pi / L) ^ 2 := by positivity
  have h := (div_le_div_iff_of_pos_right hpos).mpr hgap
  rw [div_self hpos.ne'] at h
  simpa only [add_mul, one_mul, div_eq_inv_mul, add_comm] using add_le_add_left h (rectangularSymbol period k)

/-- Positive Laplacian symbol on a rectangular torus times one Euclidean line. -/
noncomputable def mixedSymbol {d : ℕ} (period : SideLengths d) (k : Fin d → ℤ) (ξ : ℝ) : ℝ :=
  rectangularSymbol period k + ξ ^ 2

theorem mixedSymbol_gap_of_periodicMode {d : ℕ} (period : SideLengths d) {k : Fin d → ℤ}
    (hk : k ≠ 0) {L : ℝ} (hL : 0 < L) (hperiod : ∀ j, (period j : ℝ) ≤ L) (ξ : ℝ) :
    (2 * Real.pi / L) ^ 2 ≤ mixedSymbol period k ξ :=
  (rectangularSymbol_gap period hk hL hperiod).trans (le_add_of_nonneg_right (sq_nonneg ξ))

/-- Even after excluding the origin, the zero periodic mode has no positive uniform gap. -/
theorem mixedSymbol_arbitrarily_small {d : ℕ} (period : SideLengths d) {g : ℝ} (hg : 0 < g) :
    ∃ ξ : ℝ, 0 < ξ ∧ mixedSymbol period 0 ξ < g := by
  refine ⟨Real.sqrt g / 2, by positivity, ?_⟩
  simp only [mixedSymbol, rectangularSymbol_zero, zero_add]
  nlinarith [Real.sq_sqrt hg.le]

/-- The gap fails on a set of positive line measure in the zero periodic fibre.
Every angular frequency in the interval `(0, √g)` lies below the proposed gap. -/
theorem mixedSymbol_low_positive_measure {d : ℕ} (period : SideLengths d) {g : ℝ} (hg : 0 < g) :
    0 < MeasureTheory.volume {ξ : ℝ | 0 < ξ ∧ mixedSymbol period 0 ξ < g} := by
  have hsub : Set.Ioo 0 (Real.sqrt g) ⊆ {ξ : ℝ | 0 < ξ ∧ mixedSymbol period 0 ξ < g} := by
    intro ξ hξ
    refine ⟨hξ.1, ?_⟩
    simpa only [mixedSymbol, rectangularSymbol_zero, zero_add, ← sq, Real.sq_sqrt hg.le] using
      mul_self_lt_mul_self hξ.1.le hξ.2
  apply lt_of_lt_of_le _ (MeasureTheory.measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
  exact Real.sqrt_pos.mpr hg

end DimensionDomainBatch.Frequency
