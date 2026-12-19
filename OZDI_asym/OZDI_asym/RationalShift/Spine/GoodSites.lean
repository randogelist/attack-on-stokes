import OZDI_asym.DensityOne
import Mathlib.Tactic.Linarith

/-! The selected density-one set is infinite. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.RationalShift

open Filter DensityOne

theorem good_infinite : goodSites.Infinite := by
  classical
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have bound (N : ℕ) : goodCount N ≤ B := by
    unfold goodCount windowCount
    rw [← Finset.card_range B]
    apply Finset.card_le_card
    intro j hj
    have hu : 0 + j + 1 ≤ B := hB (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨N, hl, hr⟩ := ((OZDI_Density_One_one_sub_delta (1 / 2) (by norm_num)).and
    (eventually_gt_atTop (2 * B))).exists
  have h₁ : (goodCount N : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (bound N)
  have h₂ : (2 : ℝ) * B < (N : ℝ) := by exact_mod_cast hr
  linarith

end Secondgen.Admission.OZDIAsym.RationalShift

end
