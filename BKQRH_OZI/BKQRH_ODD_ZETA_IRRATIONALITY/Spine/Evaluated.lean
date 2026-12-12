import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Implication

/-! Intermediate statements taking the earlier, higher-level proof obligations. -/
namespace BKQ

/-- The requested implication, stated with the actual Riemann zeta function. -/
theorem odd_from_evaluated_pairs
    (hp : PrimeLimitEvaluation) (ha : AperyAtThree) (hd : DiskBounds)
    (h : PrimeBKQRH) :
    ∀ k : ℕ, 1 ≤ k → Irrational (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re := by
  obtain ⟨B, hb, hB⟩ := h
  exact odd_of_strip hp ha hd hb hB

/-- The reverse direction needs no disk estimates and no Apéry input. -/
theorem converse_from_evaluated_pairs (hp : PrimeLimitEvaluation)
    (hr : StripRH) (ho : AllOddIrrational) : PrimeBKQRH := by
  have hb := mixture_from_pairs hp
  exact ⟨mixture, hb, strip_of_rh_and_odd hp hb hr ho⟩

/-- BX-06 with all unproved inputs explicit. -/
theorem equivalence_from_evaluated_pairs
    (hp : PrimeLimitEvaluation) (ha : AperyAtThree) (hd : DiskBounds) :
    PrimeBKQRH ↔ StripRH ∧ AllOddIrrational := by
  constructor
  · rintro ⟨B, hb, h⟩
    exact (strip_iff hp ha hd hb).mp h
  · rintro ⟨hr, ho⟩
    exact converse_from_evaluated_pairs hp hr ho

end BKQ
