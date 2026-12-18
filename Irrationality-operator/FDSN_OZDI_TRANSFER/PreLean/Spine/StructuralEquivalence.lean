import CX_01_OZDI.Spine.S01_MinimalRelation
import CX_01_OZDI.Spine.S02a_Summability
import CX_01_OZDI.Spine.S02b_Separation
import CX_01_OZDI.Spine.S04d_BoundaryBridge
import CX_01_OZDI.Spine.R05_FunctionalAnnihilation

/-!
PreLean structural layer.

This module composes the existing candidate source lemmas into the
structural equivalence OZDI.Statement ↔ FunctionalAnnihilation.
It does not use RH and does not claim that the imported candidate
modules have passed native compilation at the current source revision.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean

open CX01OZDI

/-- Polynomial descent assembled from the coefficient identity and
strict partial-degree reduction already isolated in S01. -/
theorem minimalRelationBridge_derived : MinimalRelationBridge :=
  minimal_relation_of_descent
    (polynomial_descent_of_partial_facts
      (constant_of_partial_coefficients partial_coefficient_derived)
      strict_partial_degree_derived)

/-- The structural equivalence between numerical odd-zeta algebraic
independence and annihilation by the canonical P-functional.

The reverse implication uses the existing natural-index coefficient
separation theorem. No prime restriction is needed: every positive
integer square is a pole of the P-functional. -/
theorem ozdi_iff_functionalAnnihilation :
    OZDI.Statement ↔ FunctionalAnnihilation := by
  constructor
  · exact annihilation_of_ozdi
  · intro hfa
    by_contra hnot
    obtain ⟨p, hp, hrel, hgrad⟩ :=
      minimalRelationBridge_derived hnot
    obtain ⟨n, hn⟩ := separation_derived p hgrad
    have hbounded : BoundaryBounded := by
      intro q hq N
      refine ⟨0, le_rfl, ?_⟩
      intro y hy hy1
      have hz :
          PFunctional q
            ((((N : ℂ) + 1)^2) + (y : ℂ) * Complex.I) = 0 :=
        hfa q hq _
      simp [hz]
    have hcoeff :
        coefficient p n = 0 :=
      coefficient_zero_of_bounded
        boundary_estimate_derived
        summability_derived
        hbounded p hrel n
    exact hn hcoeff

end FDSNOZDITransfer.PreLean
