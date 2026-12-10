import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryHybridScalarCapstone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.WitnessedSingleScalarDefect_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
A literal one-sequence WA07 witness supplies the sharp hybrid scalar research
content consumed by the actual Montgomery capstone.
-/
theorem witnessedSingleScalar_to_hybridResearchContent
    (W : WA07WitnessedSingleScalarDefect) :
    ActualWA07HybridScalarResearchContent := by
  have h := witnessedSingleScalar_to_researchContent W
  exact
    { upper := h.1
      face := h.2 }

/--
Actual-zeta Montgomery capstone from one witnessed vanishing scalar defect
sequence.

The theorem-port support remains explicit in ActualWA07HybridScalarSupport.
The only research argument is the single witnessed defect W.
-/
theorem ACTUAL_MONTGOMERY_FROM_WITNESSED_SINGLE_SCALAR_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07HybridScalarSupport hRH)
    (W : WA07WitnessedSingleScalarDefect) :
    MontgomeryMaximalPNT actualPrimeCountingProfile :=
  ACTUAL_MONTGOMERY_FROM_HYBRID_SCALAR_WA07
    hRH S (witnessedSingleScalar_to_hybridResearchContent W)

/-- Proposition-level facade for the same single-sequence endpoint. -/
theorem ACTUAL_MONTGOMERY_FROM_WITNESSED_SINGLE_SCALAR_LAW
    (hRH : RiemannHypothesis)
    (S : ActualWA07HybridScalarSupport hRH)
    (hW : WA07WitnessedSingleScalarLaw) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  rcases hW with ⟨W⟩
  exact ACTUAL_MONTGOMERY_FROM_WITNESSED_SINGLE_SCALAR_WA07 hRH S W

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
