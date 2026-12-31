import CollatzDeltaOne.Monks.RozierLBH.Spine.Descent
import CollatzDeltaOne.Monks.Spine.Contradiction

/-! Full ordinary Collatz under Rozier's Lower Bound Hypothesis alone.
The Monks arithmetic condition is a consequence of the ordinary endpoint. -/
namespace CollatzDeltaOne.Monks.RozierLBH

set_option autoImplicit false

theorem main (h : CX_LIT_LBH) : CollatzDensity.OrdinaryCollatz :=
  CollatzDensity.collatz_iff_ordinary.mp (shortcut h)

theorem statement_proof : Statement := main

theorem ordinary (h : CX_LIT_LBH) :
    ∀ n : ℕ, 0 < n → ∃ t : ℕ, CollatzDensity.ordinaryOrbit t n = 1 :=
  main h

theorem arith (h : CX_LIT_LBH) : CollatzDeltaOne.Monks.CX_arith :=
  CollatzDeltaOne.Monks.arith_of_collatz (main h)

theorem progression (h : CX_LIT_LBH) : CollatzDeltaOne.Monks.Progression :=
  CollatzDeltaOne.Monks.progression_iff.mpr (main h)

end CollatzDeltaOne.Monks.RozierLBH

#print CollatzDeltaOne.Monks.RozierLBH.CX_LIT_LBH
#print CollatzDeltaOne.Monks.RozierLBH.Bound
#check CollatzDeltaOne.Monks.RozierLBH.main
#check CollatzDeltaOne.Monks.RozierLBH.ordinary
#check CollatzDeltaOne.Monks.RozierLBH.arith
#print axioms CollatzDeltaOne.Monks.RozierLBH.prefix_fourth
#print axioms CollatzDeltaOne.Monks.RozierLBH.log_bound
#print axioms CollatzDeltaOne.Monks.RozierLBH.square_descent
#print axioms CollatzDeltaOne.Monks.RozierLBH.descent
#print axioms CollatzDeltaOne.Monks.RozierLBH.shortcut
#print axioms CollatzDeltaOne.Monks.RozierLBH.main
#print axioms CollatzDeltaOne.Monks.RozierLBH.statement_proof
#print axioms CollatzDeltaOne.Monks.RozierLBH.ordinary
#print axioms CollatzDeltaOne.Monks.RozierLBH.arith
#print axioms CollatzDeltaOne.Monks.RozierLBH.progression
