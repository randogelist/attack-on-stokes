import FrontierArchive.ConstructionFix.FrontierALocalization

set_option autoImplicit false

noncomputable section

/-!
# Frontier A: rigorous equivalence and construction firewall

This module makes the logical status of the localization route explicit.

There are two distinct facts:

1. `Collatz` itself constructs a localization certificate: under Collatz every
   actual failure layer is empty, so the empty carrier is a concrete witness.
   This construction uses no literature theorem.

2. In the opposite direction, a localization certificate gives Frontier A
   unconditionally, and the presently retained route from Frontier A to
   ordinary Collatz uses the single fixed-target predecessor-density theorem
   represented by `MAZUR_2026_PREDECESSOR_DENSITY`.

Thus, relative to that literature binding, existence of a localization
certificate is exactly equivalent to ordinary Collatz.  This is a rigorous
*equivalence plus construction direction*, but it is deliberately not
misreported as an unconditional construction of the certificate: the actual
A-tier closure target is still a no-input term of
`FrontierALocalizationCertificate`.
-/

namespace CollatzFrontierAEquivalenceConstruction

open CollatzActualProfile

/-- Under ordinary Collatz no actual square-root failure layer can contain a
point.  This is purely internal and uses no literature input. -/
theorem NO_FAILURE_LAYER_OF_COLLATZ
    (hC : CollatzBrutalChain.Collatz) {k n : ℕ} :
    ¬ CollatzActualProfile.failureLayer k n := by
  intro hLayer
  have hBad : CollatzHypothesisDischarge.Bad n :=
    CollatzActualProfile.FAILURE_LAYER_BAD hLayer
  exact hBad.2 (hC n hBad.1)

/-- Explicit construction direction.  Assuming ordinary Collatz, choose the
empty carrier at every resolution and depth.  Since failure layers are empty,
localization is immediate and the count envelope has zero error. -/
def localizationCertificateOfCollatz
    (hC : CollatzBrutalChain.Collatz) :
    CollatzFrontierALocalization.FrontierALocalizationCertificate where
  carrier := fun _s _k _n => False
  cutoff := fun _s => 0
  countError := fun _s => 0
  countError_nonneg := by
    intro s
    exact le_rfl
  carrier_count := by
    intro s k N
    have hnon :
        0 ≤ CollatzFrontierATransport.slopeGeometricBound s * (N : ℝ) :=
      mul_nonneg
        (CollatzFrontierATransport.SLOPE_GEOMETRIC_BOUND_NONNEG s)
        (Nat.cast_nonneg N)
    simpa [DaggerMazur.positiveCountR] using hnon
  localize := by
    intro s k n hcut hLayer
    exact (NO_FAILURE_LAYER_OF_COLLATZ hC) hLayer

/-- The construction direction packaged as existence. -/
theorem COLLATZ_CONSTRUCTS_LOCALIZATION_CERTIFICATE
    (hC : CollatzBrutalChain.Collatz) :
    Nonempty CollatzFrontierALocalization.FrontierALocalizationCertificate :=
  ⟨localizationCertificateOfCollatz hC⟩

/-- With any actual fixed-target predecessor-density theorem, certificate
existence is exactly equivalent to ordinary Collatz.  The reverse direction
is the explicit empty-carrier construction above. -/
theorem LOCALIZATION_EXISTENCE_IFF_COLLATZ
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    Nonempty CollatzFrontierALocalization.FrontierALocalizationCertificate ↔
      CollatzBrutalChain.Collatz := by
  constructor
  · rintro ⟨C⟩
    exact CollatzFrontierA.FRONTIER_A_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
      (CollatzFrontierALocalization.LOCALIZATION_CERTIFICATE_IMPLIES_FRONTIER_A C)
      hPred
  · exact COLLATZ_CONSTRUCTS_LOCALIZATION_CERTIFICATE

/-- Specialization to the sole Mazur literature binding retained by this
package. -/
theorem MAZUR_LOCALIZATION_EXISTENCE_IFF_COLLATZ :
    Nonempty CollatzFrontierALocalization.FrontierALocalizationCertificate ↔
      CollatzBrutalChain.Collatz :=
  LOCALIZATION_EXISTENCE_IFF_COLLATZ
    CollatzMazurLiterature.MAZUR_2026_PREDECESSOR_DENSITY

/-- Relative to the same predecessor-density result, localization-certificate
existence is also exactly Frontier A. -/
theorem MAZUR_LOCALIZATION_EXISTENCE_IFF_FRONTIER_A :
    Nonempty CollatzFrontierALocalization.FrontierALocalizationCertificate ↔
      CollatzFrontierA.FrontierA := by
  constructor
  · rintro ⟨C⟩
    exact CollatzFrontierALocalization.LOCALIZATION_CERTIFICATE_IMPLIES_FRONTIER_A C
  · intro hFrontier
    have hC : CollatzBrutalChain.Collatz :=
      CollatzFrontierA.MAZUR_FRONTIER_A_IMPLIES_COLLATZ hFrontier
    exact COLLATZ_CONSTRUCTS_LOCALIZATION_CERTIFICATE hC

/-- A compact theorem exposing the requested equivalence/construction shape.
It does not assert the still-open no-input construction. -/
theorem MAZUR_RIGOROUS_EQUIVALENCE_AND_CONSTRUCTION :
    (Nonempty CollatzFrontierALocalization.FrontierALocalizationCertificate ↔
        CollatzBrutalChain.Collatz) ∧
      (CollatzBrutalChain.Collatz →
        Nonempty CollatzFrontierALocalization.FrontierALocalizationCertificate) := by
  exact ⟨MAZUR_LOCALIZATION_EXISTENCE_IFF_COLLATZ,
    COLLATZ_CONSTRUCTS_LOCALIZATION_CERTIFICATE⟩

end CollatzFrontierAEquivalenceConstruction
