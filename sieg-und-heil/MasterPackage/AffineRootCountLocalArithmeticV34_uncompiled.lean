import MasterPackage.AffineRootCountUpperBoundV34_uncompiled
import MasterPackage.AffineRootCountLowerBoundV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineRootCountLocalArithmeticV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineRootCountUpperBoundV34
open AffineRootCountLowerBoundV34

/-!
# V34 large-prime local root count — UNCOMPILED

The two cardinal directions now live in separate diagnostic ribs:

* killed residues inject into forms;
* forms inject into killed residues.

This aggregate theorem is only their antisymmetry assembly.  The split keeps a
future compiler failure bound to one exact finite injection.  No native
work-pass or certification claim is attached.
-/

/-- Outside a finite head, killed residues are in bijection with the forms. -/
theorem localRootCount_eq_card_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.localRootCount p = S.forms.card :=
  le_antisymm
    (localRootCount_le_card_of_large_prime S hEligible p hp hLarge)
    (card_le_localRootCount_of_large_prime S hEligible p hp hLarge)

#print axioms MasterPackage.AffineRootCountLocalArithmeticV34.localRootCount_eq_card_of_large_prime

end MasterPackage.AffineRootCountLocalArithmeticV34
