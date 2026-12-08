import AttackOnCollatz.Constructive27
import AttackOnCollatz.PrimeSupportClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The certificate spine and the integrated first-return spine use the same
positive shortcut-Collatz endpoint, expressed through separately named
reachability predicates. -/
theorem certificatePositiveCollatz_iff_collatzConjecture :
    Certificate.PositiveCollatz ↔ CollatzConjecture := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    exact ⟨k, hk⟩
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    exact ⟨k, hk⟩

/-- The root shortcut endpoint is also equivalent to the endpoint used by the
nested `FrontierSuper` first-return package. -/
theorem collatzConjecture_iff_frontierShortcutCollatz :
    CollatzConjecture ↔ FrontierSuper.ShortcutCollatz := by
  constructor
  · intro h n hn
    exact (reachesOne_iff_frontier n).1 (h n hn)
  · exact collatzConjecture_of_frontierShortcutCollatz

/-- Complete explicit input for the first-return-27 closure route. -/
structure FirstReturn27ClosureInput where
  divergentCapture : DivergentOrbitHitsTwentyModTwentySeven
  cycleCapture : NontrivialCycleHitsTwentyModTwentySeven
  wellFounded : WellFounded FrontierSuper.FirstReturn27

/-- Complete explicit input for the two-prime-support closure route. -/
structure PrimeSupportClosureInput where
  basin : Certificate.BasinPrimeSupport
  unsupportedDescent : Certificate.DescendingUnsupportedPrimeSupport

/-- The first-return-27 route lands at the common root endpoint. -/
theorem FirstReturn27ClosureInput.sound
    (input : FirstReturn27ClosureInput) : CollatzConjecture :=
  MONKS_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    input.divergentCapture input.cycleCapture input.wellFounded

/-- The prime-support route lands at the same common root endpoint. -/
theorem PrimeSupportClosureInput.sound
    (input : PrimeSupportClosureInput) : CollatzConjecture :=
  certificatePositiveCollatz_iff_collatzConjecture.mp
    (COLLATZ_A_TIER_PRIME_SUPPORT_CLOSURE
      input.basin input.unsupportedDescent)

/-- The first-return route can therefore be consumed by the certificate-side
endpoint without changing its mathematical conclusion. -/
theorem FirstReturn27ClosureInput.certificateSound
    (input : FirstReturn27ClosureInput) : Certificate.PositiveCollatz :=
  certificatePositiveCollatz_iff_collatzConjecture.mpr input.sound

/-- Once the two prime-support statements hold, no bad positive orbit exists;
therefore the direct `20 mod 27` bad-orbit capture premise is satisfied
vacuously. This does not establish well-foundedness of the first-return
relation. -/
theorem PrimeSupportClosureInput.badOrbitCapture27
    (input : PrimeSupportClosureInput) :
    BadOrbitHitsTwentyModTwentySeven := by
  intro n hn hbad
  have hreach : FrontierSuper.ReachesOne n :=
    (reachesOne_iff_frontier n).1 (input.sound n hn)
  exact (hbad hreach).elim

/-- The nontrivial-cycle capture clause is likewise vacuous after the
prime-support route has already established convergence. -/
theorem PrimeSupportClosureInput.cycleCapture27
    (input : PrimeSupportClosureInput) :
    NontrivialCycleHitsTwentyModTwentySeven := by
  intro x p hx hp hbad hperiod
  have hreach : FrontierSuper.ReachesOne x :=
    (reachesOne_iff_frontier x).1 (input.sound x hx)
  exact (hbad hreach).elim

/-- The two currently developed A-Tier receiving routes. The constructors keep
all open inputs explicit; this type does not identify or prove those inputs. -/
inductive ATierCollatzClosureRoute : Type where
  | firstReturn27 (input : FirstReturn27ClosureInput)
  | primeSupport (input : PrimeSupportClosureInput)

/-- Either complete route proves the common root Collatz endpoint. -/
theorem ATierCollatzClosureRoute.sound
    (route : ATierCollatzClosureRoute) : CollatzConjecture := by
  cases route with
  | firstReturn27 input => exact input.sound
  | primeSupport input => exact input.sound

/-- Unified certificate-side endpoint for either complete route. -/
theorem COLLATZ_A_TIER_CLOSURE_JUNCTION
    (route : ATierCollatzClosureRoute) : Certificate.PositiveCollatz :=
  certificatePositiveCollatz_iff_collatzConjecture.mpr route.sound

end AttackOnCollatz
