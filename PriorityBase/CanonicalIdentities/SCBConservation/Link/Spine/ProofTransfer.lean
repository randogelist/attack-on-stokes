import SCBConservation.Unconditional.main
import SCBConservation.main
import SCBConservation.Link.Spine.StandardTruth

/-!
Project the ZFC identification into the two implications, use the r2
eliminator, then interpret the translated proof in the standard model.
-/
set_option autoImplicit false
namespace SCBConservation.Link

private theorem closed_imp {p q : F} (hp : p.Closed) (hq : q.Closed) :
    (p.imp q).Closed := by
  intro i hi
  rcases hi with h | h
  · exact hp i h
  · exact hq i h

theorem implications (P : Presentation) :
    Proves ZFC (P.S.imp P.D.statement) ∧ Proves ZFC (P.D.statement.imp P.S) := by
  have hc : P.D.statement.Closed := HF.sentence_closed P.D.closed
  constructor
  · apply Unconditional.base_completeness _ (closed_imp P.closed hc)
    intro M hm ρ
    exact ((eval_bi M ρ _ _).mp (P.reduction.sound M hm ρ)).mp
  · apply Unconditional.base_completeness _ (closed_imp hc P.closed)
    intro M hm ρ
    exact ((eval_bi M ρ _ _).mp (P.reduction.sound M hm ρ)).mpr

/-- Only conservation of this particular arithmetic sentence is needed. -/
theorem remove_for (P : Presentation)
    (dropCH : Proves ZFC_CH P.D.statement → Proves ZFC P.D.statement) :
    Proves ZFC_CH P.S ↔ Proves ZFC P.S := by
  refine ⟨?_, Unconditional.introduce_CH⟩
  intro h
  obtain ⟨fwd, back⟩ := implications P
  exact Proves.mp back (dropCH (Proves.mp (fwd.extendBy CH) h))

theorem remove_CH (P : Presentation) (L : Unconditional.ConstructibleCase) :
    Proves ZFC_CH P.S ↔ Proves ZFC P.S :=
  remove_for P (Unconditional.for_test (Unconditional.of_constructible_case L) P.D).mp

/-- No CH assumption or converse completeness for standard truth is used. -/
theorem test_standard {D : Test} (h : Proves ZFC D.statement) :
    Standard.Uniform D :=
  (Standard.budget_iff D).mp (Universe.standard_truth (φ := D.body) h)

theorem base_standard (P : Presentation) (h : Proves ZFC P.S) :
    Standard.Uniform P.D :=
  test_standard (D := P.D) (Proves.mp (implications P).1 h)

theorem ch_standard (P : Presentation) (L : Unconditional.ConstructibleCase)
    (h : Proves ZFC_CH P.S) : Proves ZFC P.S ∧ Standard.Uniform P.D := by
  have hb := (remove_CH P L).mp h
  exact ⟨hb, base_standard P hb⟩

end SCBConservation.Link
