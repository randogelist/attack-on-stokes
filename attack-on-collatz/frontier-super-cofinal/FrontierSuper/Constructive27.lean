import FrontierSuper.Capture27
import FrontierSuper.ReturnMeasure27
import FrontierSuper.LexReturnMeasure27
import FrontierSuper.LexReturnCertificate27
import FrontierSuper.ReturnCertificate27
import FrontierSuper.AffineReturnCertificate27

/-!
# Constructive `20 mod 27` Collatz front door

The published strongly-sufficient input is separated into divergent-orbit and
nontrivial-cycle clauses. Six termination interfaces are retained:

* abstract well-foundedness of the first-return relation;
* an arbitrary measure into any well-founded target relation;
* a lexicographic pair of natural measures;
* a finite phase/depth lexicographic certificate;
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

/-- The two capture inputs plus a measure into an arbitrary well-founded
relation imply shortcut Collatz. -/
theorem MONKS_AND_RETURN_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
    {α : Type*} {r : α → α → Prop}
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (hWF : WellFounded r) (measure : ℕ → α)
    (hMeasure : ReturnMeasure27 r measure) : ShortcutCollatz :=
  BAD_CAPTURE_AND_RETURN_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    hWF measure hMeasure

/-- The generic well-founded measure front door to ordinary Collatz. -/
theorem MONKS_AND_RETURN_MEASURE_27_IMPLIES_COLLATZ
    {α : Type*} {r : α → α → Prop}
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (hWF : WellFounded r) (measure : ℕ → α)
    (hMeasure : ReturnMeasure27 r measure) : Collatz :=
  BAD_CAPTURE_AND_RETURN_MEASURE_27_IMPLIES_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    hWF measure hMeasure

/-- The two capture inputs plus a lexicographic pair of natural measures imply
shortcut Collatz. -/
theorem MONKS_AND_NAT_LEX_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (phase depth : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase depth) : ShortcutCollatz :=
  BAD_CAPTURE_AND_NAT_LEX_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    phase depth hMeasure

/-- The phase-then-depth lexicographic front door to ordinary Collatz. -/
theorem MONKS_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (phase depth : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase depth) : Collatz :=
  BAD_CAPTURE_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    phase depth hMeasure

/-- The two capture inputs plus a valid finite phase/depth certificate imply
shortcut Collatz. -/
theorem MONKS_AND_FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteLexReturnCertificate27) (depth : ℕ → ℕ)
    (hvalid : C.Valid depth) : ShortcutCollatz :=
  FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C depth hvalid

/-- The finite phase/depth certificate front door to ordinary Collatz. -/
theorem MONKS_AND_FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteLexReturnCertificate27) (depth : ℕ → ℕ)
    (hvalid : C.Valid depth) : Collatz :=
  FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle hdiv hcycle)
    C depth hvalid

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
