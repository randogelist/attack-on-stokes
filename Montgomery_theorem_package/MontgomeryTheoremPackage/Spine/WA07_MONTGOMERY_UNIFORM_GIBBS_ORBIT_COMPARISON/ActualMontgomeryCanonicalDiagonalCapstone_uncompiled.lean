import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryHybridScalarCapstone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CanonicalDiagonalWA07_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Canonical diagonal WA07 law supplies the sharp hybrid scalar research content.
-/
theorem canonicalDiagonal_to_hybridResearchContent
    (W : WA07CanonicalDiagonalWitness) :
    ActualWA07HybridScalarResearchContent := by
  have h := canonicalDiagonal_to_sectorLaws W
  exact
    { upper := h.1
      face := h.2 }

/--
Actual-zeta Montgomery capstone from the canonical diagonal WA07 endpoint.

All tolerances are fixed to 1/(n+1); the research input carries only the
threshold and finite arithmetic witnesses.
-/
theorem ACTUAL_MONTGOMERY_FROM_CANONICAL_DIAGONAL_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07HybridScalarSupport hRH)
    (W : WA07CanonicalDiagonalWitness) :
    MontgomeryMaximalPNT actualPrimeCountingProfile :=
  ACTUAL_MONTGOMERY_FROM_HYBRID_SCALAR_WA07
    hRH S (canonicalDiagonal_to_hybridResearchContent W)

/-- Proposition-level canonical diagonal capstone. -/
theorem ACTUAL_MONTGOMERY_FROM_CANONICAL_DIAGONAL_LAW
    (hRH : RiemannHypothesis)
    (S : ActualWA07HybridScalarSupport hRH)
    (hW : WA07CanonicalDiagonalLaw) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  rcases hW with ⟨W⟩
  exact ACTUAL_MONTGOMERY_FROM_CANONICAL_DIAGONAL_WA07 hRH S W

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
