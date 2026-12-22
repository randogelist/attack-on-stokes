import PrimeHarness.main

/-! Small regression examples for a later worker check, isolated from the main proofs. -/
set_option autoImplicit false
namespace PrimeHarness.Examples

-- A sample two-code test using 0 and 1/3 at every index.
def thirds : Test := fun _ M => pairGap M 0 (roundRatio 3 (M : ℤ))

example : pairGap 11 (-1) 1 = true := by decide
example : pairGap 11 0 10 = false := by decide
example : pairGap 11 4 4 = false := by decide
example : pairGap 0 4 7 = false := by decide
example : roundRatio 2 (-3) = -1 := by decide
example : search thirds 2 0 0 = none := by decide
example : search thirds 2 0 2 = none := by decide
example : search thirds 2 0 3 = some 3 := by decide
example : search thirds 2 0 5 = some 3 := by decide
example : verify thirds 2 0 3 = true := by decide
example : verify thirds 2 0 0 = false := by decide
example : verify thirds 4 0 3 = false := by decide

example (x : ℝ) (E : Enclosure (massValue x)) (d : ℕ) (p : ℕ)
    (h : E.rounding.test d p = true) : Separated (massValue x d) :=
  E.rounding.sound d p h

example (x : ℝ) (R : Rounding (massValue x)) (h : OnePrime R.test) :
    Transcendental ℤ x :=
  (PrimeHarness.transcendental_iff x R).mp h

end PrimeHarness.Examples
