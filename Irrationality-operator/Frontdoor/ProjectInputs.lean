import Frontdoor.GeneralSystem

/-!
# Authorized project inputs for the soft FRONTDOOR assembly

The user explicitly authorized using project theorems as axioms on
6 December 2026. This file records exactly the two selected interfaces.

`AX_GENERAL_WITNESSED_FRONTIER_CORE` is the arithmetic/topology projection
of the existing B-Tier `GENERAL_WITNESSED_FRONTIER`, Sections 1--3 of
`NUMBER_FRONTIER_General_Theorem.md`.

`AX_FRONTIER_CRITICAL_MEASURE` is the generic critical-balance consequence
extracted from that proof's Section 4.2, with the explicit cover-width and
two-scale argument documented in the FRONTDOOR geometry review.

These are newly declared formal inputs backed by existing on-paper project
arguments. They are not historical native-checked declarations. A theorem
depending on them remains conditional on their exact statements until the
corresponding checked proofs replace them. The clipped cubic admission,
endpoint identifications, parameter monotonicity, and actual critical
balance are not assumed by either axiom.

Static source candidate; no native compilation is asserted.
-/

namespace NumberTheory.Frontdoor.General

/-- Project B-Tier arithmetic/topology theorem, with admission retained. -/
axiom AX_GENERAL_WITNESSED_FRONTIER_CORE
    (S : System) (hS : Admitted S) : CoreConclusion S

/-- Project B-Tier two-scale critical-measure implication. The substantive
balance hypothesis must be proved for the selected concrete integer system.
-/
axiom AX_FRONTIER_CRITICAL_MEASURE
    (S : System) (hS : Admitted S) (d : ℝ)
    (hd0 : 0 < d) (hd1 : d < 1)
    (balance : CriticalBalance S d) :
    0 < MeasureTheory.Measure.hausdorffMeasure d (H S) ∧
    MeasureTheory.Measure.hausdorffMeasure d (H S) < ⊤

end NumberTheory.Frontdoor.General
