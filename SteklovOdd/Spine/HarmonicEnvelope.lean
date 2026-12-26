import Spine.HarmonicProduct
import Spine.EnvelopeBudget

/-! Using the actual frequency in Cauchy–Schwarz replaces the number
of modes in the envelope bound by the corresponding harmonic sum. -/

namespace SteklovOdd

theorem halfEnvelope_sq_harmonic (v : ℕ → ℝ) (N : ℕ) :
    halfEnvelope v N ^ 2 * (Real.pi / 2) ≤ harmonicSum N * halfCost v N := by
  let w (i : ℕ) := Real.sqrt ((i + 1 : ℕ) : ℝ)
  let f (i : ℕ) := 1 / w i
  let g (i : ℕ) := w i * |v i|
  have hw (i : ℕ) : 0 < w i := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos i))
  have hs (i : ℕ) : w i ^ 2 = ((i + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hfg (i : ℕ) : f i * g i = |v i| := by
    unfold f g
    rw [← mul_assoc, div_mul_cancel₀ _ (hw i).ne', one_mul]
  have hf (i : ℕ) : f i ^ 2 = 1 / ((i + 1 : ℕ) : ℝ) := by
    unfold f
    rw [div_pow, one_pow, hs]
  have hg (i : ℕ) : g i ^ 2 = ((i + 1 : ℕ) : ℝ) * (v i) ^ 2 := by
    unfold g
    rw [mul_pow, hs, sq_abs]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
  simp only [hfg, hf, hg] at hc
  unfold halfEnvelope harmonicSum halfCost
  exact (mul_le_mul_of_nonneg_right hc Real.pi_div_two_pos.le).trans_eq (by ring)

theorem harmonic_envelope_excess {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (h : 2 * harmonicSum N * t ≤ oddCosRecip t) :
    excessCost (halfSeries v N) t 0 (halfEnvelope v N ^ 2) ≤ oddCosRecip t * halfCost v N := by
  rw [excess_envelope]
  have he := mul_le_mul_of_nonneg_right (halfEnvelope_sq_harmonic v N) ht.1.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (halfCost_nonneg v N))
  linarith only [he]

end SteklovOdd
