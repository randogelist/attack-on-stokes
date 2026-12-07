import FrontierSuper.Capture27
import FrontierSuper.ReturnCertificate27
import FrontierSuper.AffineReturnCertificate27

/-!
# Constructive `20 mod 27` Collatz front door

The published strongly-sufficient input is separated into divergent-orbit and
nontrivial-cycle clauses. Three termination interfaces are retained:

* abstract well-foundedness of the first-return relation;
* a residue-only rank table, useful as a bounded-return baseline;
* a state-dependent affine potential.

The abstract endpoint is the stable front door. The concrete certificate
interfaces are sufficient providers, not restrictions on future designs.
-/

set_option autoImplicit false

namespace FrontierSuper

/-- The two Monks-style capture inputs plus abstract well-foundedness of the
first-return relation imply shortcut Collatz. -/
theorem MONKS_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (hWF : WellFounded FirstReturn27) : ShortcutCollatz :=
  BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    hWF

/-- The abstract first-return termination front door to ordinary Collatz. -/
theorem MONKS_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (hWF : WellFounded FirstReturn27) : Collatz :=
  BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    hWF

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

/-- The finite-state affine front door to ordinary Collatz. -/
theorem MONKS_AND_AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : AffineReturnCertificate27) (hvalid : C.Valid) : Collatz :=
  AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C hvalid

end FrontierSuper
