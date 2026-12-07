import FrontierSuper.Capture27
import FrontierSuper.ReturnCertificate27

/-!
# Constructive `20 mod 27` Collatz front door

The published strongly-sufficient input is separated into divergent-orbit and
nontrivial-cycle clauses.  The remaining new object is one valid finite
first-return certificate.
-/

set_option autoImplicit false

namespace FrontierSuper

/-- The two Monks-style capture inputs plus one valid finite return certificate
imply shortcut Collatz. -/
theorem MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27) (hvalid : C.Valid) :
    ShortcutCollatz :=
  FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C hvalid

/-- The two Monks-style capture inputs plus one valid finite return certificate
imply ordinary positive-integer Collatz. -/
theorem MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27) (hvalid : C.Valid) : Collatz :=
  FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C hvalid

end FrontierSuper
