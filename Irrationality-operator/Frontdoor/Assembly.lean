import Frontdoor.ArithmeticClosure
import Frontdoor.DimensionClosure
import Frontdoor.PerfectCardinality
import Frontdoor.GeometryContracts

/-!
# Conditional FRONTDOOR assembly

This proves only the implication from three explicit open certificates.
No instance of those certificates is supplied here. In particular this file
does not declare the intended unconditional `frontdoor` endpoint.
Static source candidate; all new proof bodies await native verification.
-/

namespace NumberTheory.Frontdoor

theorem interiorMeasureCertificate_of_geometry
    (bridge : CriticalMeasureBridge) (b : ℕ) (hb : 2 ≤ b)
    (geometry : ∀ s : ℝ, 0 < s → s < 1 → InteriorGeometry b s) :
    InteriorMeasureCertificate b := by
  refine ⟨?_⟩
  intro s hs ht
  exact bridge b hb s hs ht (geometry s hs ht)

/-- Explicitly conditional assembly. The input certificates must be proved
for the fixed definitions before the unconditional theorem can be declared. -/
theorem frontdoor_of_certificates (b : ℕ)
    (arithmetic : ArithmeticCertificate b)
    (topology : TopologyCertificate b)
    (measure : InteriorMeasureCertificate b) : Statement b := by
  have hmono := nested_of_arithmetic arithmetic
  have hanchor := anchor_of_arithmetic arithmetic
  have hdim := hausdorffDimension_eq_of_interiorMeasure
    (H b) hmono measure.critical
  refine {
    endpoint_zero := endpoint_zero_of_arithmetic arithmetic
    endpoint_one := endpoint_one_of_arithmetic arithmetic
    strict_nested := strictNested_of_dimension (H b) hmono hdim
    anchor := hanchor
    location_irrational := location_irrational_of_arithmetic arithmetic
    continuum := ?_
    compact := topology.compact
    perfect := topology.perfect
    dimension := hdim
    interior_measure := measure.critical
  }
  intro s hs ht
  exact cardinality_eq_continuum_of_perfect
    (topology.perfect s hs ht) ⟨alpha b, hanchor s hs ht⟩

end NumberTheory.Frontdoor
