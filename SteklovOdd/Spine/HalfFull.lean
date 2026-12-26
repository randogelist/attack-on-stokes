import Spine.HalfBessel
import Spine.HalfWeight

/-! At full mass the zero shift works for every finite cosine series. -/

namespace SteklovOdd

noncomputable def halfCost (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.pi / 2 * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (v i) ^ 2

def HalfEstimate (w : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ (v : ℕ → ℝ) (N : ℕ), ∃ d : ℝ,
    halfMass w (fun x => halfSeries v N x - d) ≤ oddCosRecip t * halfCost v N

theorem HalfWeight.series_mass_le_cost {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (v : ℕ → ℝ) (N : ℕ) : halfMass w (halfSeries v N) ≤ halfCost v N := by
  refine (hw.mass_le (continuous_halfSeries v N)).trans ?_
  rw [halfSeries_sq, halfCost]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (half_pos Real.pi_pos).le
  intro i _
  exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos i))

theorem halfEstimate_full {w : ℝ → ℝ} (hw : HalfWeight w 1) : HalfEstimate w 1 := by
  intro v N
  refine ⟨0, ?_⟩
  simpa only [sub_zero, oddCosRecip_one, one_mul] using hw.series_mass_le_cost v N

end SteklovOdd
