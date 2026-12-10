import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CanonicalDiagonalWA07_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryCanonicalDiagonalCapstone_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine

/--
Canonical active WA07 endpoint.

Historical namespace:
  WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

Optimized semantic endpoint:
  one canonical diagonal orbit-functional defect law.
-/
namespace WA07_MONTGOMERY_CANONICAL_DIAGONAL

abbrev Holds : Prop :=
  WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.WA07CanonicalDiagonalLaw

theorem holds_iff :
    Holds ↔
      WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.
        WA07CanonicalDiagonalLaw :=
  Iff.rfl

/--
Actual-zeta Montgomery capstone from the canonical WA07 endpoint and explicit
theorem-port support.
-/
theorem ACTUAL_MONTGOMERY_MAXIMAL_PNT
    (hRH : RiemannHypothesis)
    (S :
      WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.
        ActualWA07HybridScalarSupport hRH)
    (h : Holds) :
    MontgomeryMaximalPNT actualPrimeCountingProfile :=
  WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.
    ACTUAL_MONTGOMERY_FROM_CANONICAL_DIAGONAL_LAW hRH S h

end WA07_MONTGOMERY_CANONICAL_DIAGONAL
end Spine
end MontgomeryTheoremPackage
