import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two Fourier identities for the upper trial space in BX07. -/

namespace SteklovOdd

/-- Modulating a function by the j-th character translates its coefficients.
The equality is at the level of integrands, with no summability assumption. -/
theorem fourierCoeff_modulate {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) (j n : ℤ) :
    fourierCoeff (fun x => fourier j x * f x) n = fourierCoeff f (n - j) := by
  have he : -(n - j) = -n + j := by ring
  unfold fourierCoeff
  simp only [he, fourier_add, smul_eq_mul, mul_assoc]

/-- At the edge of the frequency gap one summand can vanish. -/
theorem paired_shift (n j : ℤ) (hj : |j| ≤ n) :
    |n + j| + |-n + j| = 2 * n := by
  obtain ⟨hl, hr⟩ := abs_le.mp hj
  rw [abs_of_nonneg (show 0 ≤ n + j by linarith),
    abs_of_nonpos (show -n + j ≤ 0 by linarith)]
  ring

/-- The finite weighted sum needed before passing to the energy limit. -/
theorem paired_shift_sum (s : Finset ℤ) (w : ℤ → ℝ) (j : ℤ)
    (hj : ∀ n ∈ s, |j| ≤ n) :
    (∑ n ∈ s, ((↑(|n + j| + |-n + j|) : ℝ) * w n)) =
      ∑ n ∈ s, ((↑(2 * n) : ℝ) * w n) := by
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [paired_shift n j (hj n hn)]

end SteklovOdd
