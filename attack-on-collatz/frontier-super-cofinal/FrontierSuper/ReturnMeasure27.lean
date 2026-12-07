import FrontierSuper.FirstReturn27

/-!
# Generic well-founded measures for first returns to `20 mod 27`

The first-return closure should not be tied to a natural-valued scalar.  This
module accepts an arbitrary target relation `r`, a measure from natural inputs
into that target, and a proof that every first return decreases the measure.
Well-foundedness is pulled back along the measure and then restricted to the
actual first-return relation.
-/

set_option autoImplicit false
noncomputable section

namespace FrontierSuper

/-- Every actual first return decreases `measure` in the relation `r`. -/
def ReturnMeasure27 {α : Type*} (r : α → α → Prop)
    (measure : ℕ → α) : Prop :=
  ∀ ⦃m n : ℕ⦄, FirstReturn27 m n → r (measure m) (measure n)

/-- Pull a well-founded target relation back through a first-return measure. -/
theorem wellFoundedFirstReturn27_of_measure
    {α : Type*} {r : α → α → Prop}
    (hWF : WellFounded r) (measure : ℕ → α)
    (hMeasure : ReturnMeasure27 r measure) :
    WellFounded FirstReturn27 := by
  have hInv : WellFounded (fun m n : ℕ => r (measure m) (measure n)) :=
    WellFounded.onFun hWF
  exact hInv.mono (fun m n hret => hMeasure hret)

/-- Bad-orbit capture plus an arbitrary well-founded return measure implies
shortcut Collatz. -/
theorem BAD_CAPTURE_AND_RETURN_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
    {α : Type*} {r : α → α → Prop}
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hWF : WellFounded r) (measure : ℕ → α)
    (hMeasure : ReturnMeasure27 r measure) : ShortcutCollatz :=
  BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
    hCapture (wellFoundedFirstReturn27_of_measure hWF measure hMeasure)

/-- Bad-orbit capture plus an arbitrary well-founded return measure implies
ordinary Collatz. -/
theorem BAD_CAPTURE_AND_RETURN_MEASURE_27_IMPLIES_COLLATZ
    {α : Type*} {r : α → α → Prop}
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hWF : WellFounded r) (measure : ℕ → α)
    (hMeasure : ReturnMeasure27 r measure) : Collatz :=
  BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    hCapture (wellFoundedFirstReturn27_of_measure hWF measure hMeasure)

/-- A natural-valued ranking is one instance of the generic measure adapter. -/
theorem wellFoundedFirstReturn27_of_natRanking
    (rank : ℕ → ℕ) (hRank : ReturnRanking27 rank) :
    WellFounded FirstReturn27 :=
  wellFoundedFirstReturn27_of_measure wellFounded_lt rank hRank

end FrontierSuper
