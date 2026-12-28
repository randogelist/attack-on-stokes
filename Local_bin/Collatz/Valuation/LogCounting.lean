import ValuationBound

noncomputable section
open scoped BigOperators
namespace CollatzAV

def harmonicMass (X : ℕ) : ℝ := ∑ i ∈ Finset.range X, 1 / (i + 1 : ℝ)
def logMean (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range X, f (i + 1) / (i + 1 : ℝ)) / harmonicMass X
def badLogMass (X : ℕ) : ℝ := logMean X badIndicator
def meanDeficit (X T : ℕ) : ℝ := logMean X (deficit T)

theorem harmonicMass_nonneg (X : ℕ) : 0 ≤ harmonicMass X := by
  apply Finset.sum_nonneg
  intro i hi
  positivity

theorem harmonicMass_pos {X : ℕ} (hX : 0 < X) : 0 < harmonicMass X := by
  have h : (1 : ℝ) ≤ harmonicMass X := by
    simpa [harmonicMass] using
      (Finset.single_le_sum (s := Finset.range X) (f := fun i : ℕ => 1 / (i + 1 : ℝ))
        (a := 0) (fun i _ => by positivity) (by simpa using hX))
  linarith

theorem logMean_mono {X : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n, 0 < n → n ≤ X → f n ≤ g n) : logMean X f ≤ logMean X g := by
  apply div_le_div_of_nonneg_right _ (harmonicMass_nonneg X)
  apply Finset.sum_le_sum
  intro i hi
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact h (i + 1) (by omega) (by simpa using Finset.mem_range.mp hi)

theorem logMean_const {X : ℕ} (hX : 0 < X) (c : ℝ) :
    logMean X (fun _ => c) = c := by
  have hsum : (∑ i ∈ Finset.range X, c / (i + 1 : ℝ)) = c * harmonicMass X := by
    simp [harmonicMass, Finset.mul_sum, div_eq_mul_inv]
  unfold logMean
  rw [hsum]
  exact mul_div_cancel_right₀ c (ne_of_gt (harmonicMass_pos hX))

theorem logMean_add (X : ℕ) (f g : ℕ → ℝ) :
    logMean X (fun n => f n + g n) = logMean X f + logMean X g := by
  simp [logMean, add_div, Finset.sum_add_distrib]

theorem logMean_mul_left (X : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    logMean X (fun n => c * f n) = c * logMean X f := by
  simp [logMean, ← Finset.mul_sum, mul_div_assoc]

theorem logMean_mul_right (X : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    logMean X (fun n => f n * c) = logMean X f * c := by
  simpa [mul_comm] using logMean_mul_left X c f

theorem badLogMass_nonneg (X : ℕ) : 0 ≤ badLogMass X := by
  classical
  apply div_nonneg _ (harmonicMass_nonneg X)
  apply Finset.sum_nonneg
  intro i hi
  apply div_nonneg _ (by positivity)
  simp only [badIndicator]
  split <;> norm_num

theorem VALUATION_COUNTING_BOUND {X : ℕ} (hX : 0 < X) (T : ℕ) :
    kappa * (T : ℝ) * badLogMass X ≤
      Real.log (X : ℝ) + meanDeficit X T * Real.log 2 := by
  have h := logMean_mono (X := X)
    (f := fun n => kappa * (T : ℝ) * badIndicator n)
    (g := fun n => Real.log (X : ℝ) + deficit T n * Real.log 2) (by
      intro n hn hnX
      have hlog : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnX)
      exact (POINTWISE_VALUATION_BUDGET hn T).trans (by linarith))
  simpa only [logMean_add, logMean_mul_left, logMean_mul_right,
    logMean_const hX, badLogMass, meanDeficit] using h

theorem BAD_MASS_UPPER_BOUND {X T : ℕ} (hX : 0 < X) (hT : 0 < T) :
    badLogMass X ≤
      (Real.log (X : ℝ) + meanDeficit X T * Real.log 2) / (kappa * (T : ℝ)) := by
  apply (le_div_iff₀ (mul_pos kappa_pos (by exact_mod_cast hT))).mpr
  simpa [mul_comm, mul_left_comm, mul_assoc] using VALUATION_COUNTING_BOUND hX T

end CollatzAV
