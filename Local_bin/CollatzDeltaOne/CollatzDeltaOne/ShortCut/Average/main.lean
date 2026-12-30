import CollatzDeltaOne.ShortCut.Average.Spine.Assembly

/-! Average r4. The original interface and two more concrete sufficient
conditions all conclude the same explicit density statement. -/
namespace CollatzDeltaOne.ShortCut.Average
set_option autoImplicit false

theorem explicit_of_estimates {Y : Finset ℕ} (H : Estimates Y) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  explicit_of_strips (strips_of_estimates H)

/-- The arithmetic input remains explicit. The conclusion keeps exactly
the density statement from the r7 entry point. -/
theorem main (h : ∃ Y : Finset ℕ, Estimates Y) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨Y,hY⟩ := h
  exact explicit_of_estimates hY

/-- It is sufficient to control one chosen set of representatives. -/
theorem from_representatives {Y : Finset ℕ} (hs : Y ⊆ Inverse.layer cutDepth)
    (H : Representatives Y firstRank) (hl : LocalControl Y) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  explicit_of_estimates (estimates_of_representatives hs H hl)

/-- With estimates uniform over choices, coverage supplies the set. -/
theorem from_coverage (hc : CutCoverage)
    (hl : ∀ Y : Finset ℕ, Y ⊆ Inverse.layer cutDepth →
      Representatives Y firstRank → LocalControl Y) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  main (estimates_of_coverage hc hl)

end CollatzDeltaOne.ShortCut.Average
