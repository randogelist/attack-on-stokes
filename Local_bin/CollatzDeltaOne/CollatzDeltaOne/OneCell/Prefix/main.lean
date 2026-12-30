import CollatzDeltaOne.Spine.OneCell.PreReduced

/-! Exact r7 prefix criterion and the symbolic finite part.
This entry uses the density limit and no strict positivity input. -/
namespace CollatzDeltaOne.OneCell.Prefix
set_option autoImplicit false

theorem main :
    (∀ m : ℕ, 0 < m → m ≤ 5 * startPrecision →
      prefixCheck (rationalReserve Q L) m m 0 = true) ∧
    (CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ Extension) :=
  ⟨fun m hm hs => initial_dyadic m m hm hm hs, explicit_iff_extension⟩

theorem mass_iff_extension : FiniteMassCriterion ↔ Extension :=
  explicit_iff_finite.symm.trans explicit_iff_extension

theorem of_extension (h : Extension) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  explicit_iff_extension.mpr h

/-- For positive inputs in the finite range the answer is independent
of the witness time. The remaining extension uses the reduced test. -/
theorem reduced :
    (∀ m X T : ℕ, 0 < m → 0 < X → seedRange X = true →
      reducedCheck m X T = true) ∧
    (CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ ReducedExtension) :=
  ⟨fun m X T hm hx hs => (reduced_iff m X T).mpr (seed_test hm hx hs T),
    explicit_iff_reduced⟩

theorem mass_iff_reduced : FiniteMassCriterion ↔ ReducedExtension :=
  mass_iff_extension.trans extension_iff_reduced

end CollatzDeltaOne.OneCell.Prefix
