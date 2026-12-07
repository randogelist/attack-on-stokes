import FrontierSuper.Capture27
import FrontierSuper.ReturnCertificate27
import FrontierSuper.AffineReturnCertificate27

/-!
# Constructive `20 mod 27` Collatz front door

The published strongly-sufficient input is separated into divergent-orbit and
nontrivial-cycle clauses. Two explicit certificate interfaces are retained:

* a residue-only rank table, useful as a bounded-return baseline;
* a state-dependent affine potential, the stronger active construction target.
-/

set_option autoImplicit false

namespace FrontierSuper

/-- The two Monks-style capture inputs plus one valid finite residue-rank
certificate imply shortcut Collatz. -/
theorem MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27) (hvalid : C.Valid) :
    ShortcutCollatz :=
  FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C hvalid

/-- The two Monks-style capture inputs plus one valid finite residue-rank
certificate imply ordinary positive-integer Collatz. -/
theorem MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27) (hvalid : C.Valid) : Collatz :=
  FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C hvalid

/-- The two Monks-style capture inputs plus one valid affine return certificate
imply shortcut Collatz. -/
theorem MONKS_AND_AFFINE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : AffineReturnCertificate27) (hvalid : C.Valid) :
    ShortcutCollatz :=
  AFFINE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C hvalid

/-- The stronger finite-state affine front door to ordinary Collatz. -/
theorem MONKS_AND_AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : AffineReturnCertificate27) (hvalid : C.Valid) : Collatz :=
  AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C hvalid

end FrontierSuper
