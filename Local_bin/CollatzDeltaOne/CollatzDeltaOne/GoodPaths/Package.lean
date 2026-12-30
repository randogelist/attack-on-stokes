import CollatzDeltaOne.GoodPaths.Quantitative
import CollatzDeltaOne.GoodPaths.NCTransfer
import CollatzDeltaOne.GoodPaths.Congruence

/-!
One entry point for the unconditional theorem and the separate numerical
transfer. The ordinary density statement is independent of the three
inputs used for the r7 constant.
-/
namespace CollatzDeltaOne.GoodPaths
open Finset Filter Topology
noncomputable section
set_option autoImplicit false

theorem positive_with_rank :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ∧
    ∃ t : ℕ, ∃ δ : ℝ, 1 / (56 * drift * (4:ℝ)^(3^t:ℕ)) ≤ δ ∧ δ ≤ 1 ∧
      Tendsto share atTop (𝓝 δ) :=
  ⟨main, some_rank⟩

namespace Schedule

theorem covers_of_words {n d : ℕ} (hw : WordCover n d) : Covers n d :=
  reach n d hw

theorem explicit_of_words (hw : WordCover q s)
    (g : Fin (3^q) → ℝ) (hg : (1/13:ℝ) * (↑(3^q:ℕ) : ℝ) ≤ ∑ a, g a)
    (hs : ∀ a : Fin (3^q), ∀ y ∈ Inverse.layer s, y % 3^q = a.val → Site y (g a)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  explicit_of_sites (covers_of_words hw) g hg hs

end Schedule

#print axioms CollatzDeltaOne.GoodPaths.main
#print axioms CollatzDeltaOne.GoodPaths.positive_with_rank
#print axioms CollatzDeltaOne.GoodPaths.Schedule.explicit_of_words

end
end CollatzDeltaOne.GoodPaths
