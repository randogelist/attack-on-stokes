import CollatzDeltaOne.ShortCut.Prefix.main
import CollatzDeltaOne.ShortCut.main
import CollatzDeltaOne.ShortCut.Profile
import CollatzDeltaOne.ShortCut.Marked

/-! Separate integration target. The basic prefix equivalences do not
depend on the in-flight short-cut work. No analytic input is inferred
from the fixed-length split alone. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open Filter
set_option autoImplicit false

theorem of_seed_and_control (hs : Seed) (hc : LateControl) :
    Exact allStarts ∧ Exact oddStarts := by
  have ht := CollatzDeltaOne.ShortCut.main hs hc
  exact ⟨CollatzDeltaOne.ShortCut.Prefix.main.mp ht, odd_exact.mp ht⟩

theorem of_marked_profile (he : Profile.TerminalEstimate Profile.remaining)
    {m : ℕ → ℝ} (hm : Profile.MeanProfile m) (hl : Profile.LowerProfile m) :
    Exact allStarts ∧ Exact oddStarts := by
  have ht := Profile.marked_target he hm hl
  exact ⟨CollatzDeltaOne.ShortCut.Prefix.main.mp ht, odd_exact.mp ht⟩

theorem of_cofinal_average {ι : Type} [Fintype ι] [Nonempty ι]
    (y : ι → ℕ) (hy : ∀ i, y i ∈ Inverse.layer Profile.earlyDepth)
    (h : ∃ᶠ t : ℕ in atTop,
      (2/5 : ℝ) * Fintype.card ι ≤ ∑ i, Inverse.atNode t (y i)) :
    Exact allStarts ∧ Exact oddStarts := by
  have ht := Profile.direct_target y hy h
  exact ⟨CollatzDeltaOne.ShortCut.Prefix.main.mp ht, odd_exact.mp ht⟩

end CollatzDeltaOne.ShortCut.Prefix
