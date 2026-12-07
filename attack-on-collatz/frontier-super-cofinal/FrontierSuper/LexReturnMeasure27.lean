import FrontierSuper.ReturnMeasure27
import Mathlib.Data.Prod.Lex
import Mathlib.Order.RelClasses

/-!
# Lexicographic first-return measures

The intended next certificate has two natural components: a coarse phase and a
fine depth such as a valuation.  A first return may increase the fine component
when the coarse phase decreases; otherwise the fine component must decrease.
The lexicographic product of two natural less-than relations is well-founded.
-/

set_option autoImplicit false
noncomputable section

namespace FrontierSuper

/-- Lexicographic decrease of two natural-valued first-return measures. -/
def NatLexReturnMeasure27 (phase depth : ℕ → ℕ) : Prop :=
  ReturnMeasure27
    (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b))
    (fun n => (phase n, depth n))

/-- A lexicographic pair of natural measures proves first-return
well-foundedness. -/
theorem wellFoundedFirstReturn27_of_natLexMeasure
    (phase depth : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase depth) :
    WellFounded FirstReturn27 := by
  exact wellFoundedFirstReturn27_of_measure
    (wellFounded_lt.prod_lex wellFounded_lt)
    (fun n => (phase n, depth n)) hMeasure

/-- Bad-orbit capture plus a lexicographic natural measure implies shortcut
Collatz. -/
theorem BAD_CAPTURE_AND_NAT_LEX_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (phase depth : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase depth) : ShortcutCollatz :=
  BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
    hCapture (wellFoundedFirstReturn27_of_natLexMeasure phase depth hMeasure)

/-- Bad-orbit capture plus a lexicographic natural measure implies ordinary
Collatz. -/
theorem BAD_CAPTURE_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (phase depth : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase depth) : Collatz :=
  BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    hCapture (wellFoundedFirstReturn27_of_natLexMeasure phase depth hMeasure)

end FrontierSuper
