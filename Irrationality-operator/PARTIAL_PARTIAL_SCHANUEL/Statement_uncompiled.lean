import PARTIAL_SCHANUEL.Core_uncompiled
import PARTIAL_SCHANUEL.BranchHolomorphy
import PARTIAL_SCHANUEL.PolynomialExclusionComplete

/-!
PARTIAL_PARTIAL_SCHANUEL: full paired numerical independence for the FDSP₂
branch family. This module deliberately exposes paired germ independence as
an explicit provider; the existing FDSP2_HYPERTRANSCENDENCE_GERMS theorem
only supplies the branch-value subfamily.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialPartialSchanuel

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- The full paired germ-independence input required by PP-B1. -/
structure PairedGermIndependenceProvider
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma)
    (rho lambda : ℝ) (hlambda : 0 < lambda) : Prop where
  paired_independent :
    AlgebraicIndependent ℂ
      (branchObservationGerm b sigma c rho lambda hlambda)

/-- The countable exceptional-set specialization output required by PP-B2–B5.
This remains a provider until the germ-to-domain transfer and polynomial
zero-set construction are proved for the paired family. -/
structure PairedNumericalSpecializationProvider
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda) : Prop where
  exceptional : Set ℂ
  exceptional_countable : exceptional.Countable
  exceptional_subset_domain : exceptional ⊆ branchDomain rho
  support_card :
    ∀ I : Finset ℕ, (branchSupport I).card = 2 * I.card
  finite_specializes :
    ∀ (hGerm : AlgebraicIndependent ℂ
        (branchObservationGerm b sigma c rho lambda hlambda))
      (I : Finset ℕ) (s₀ : ℂ),
      s₀ ∈ branchDomain rho → s₀ ∉ exceptional →
      AlgebraicIndependent ℚ
        (fun j : (branchSupport I).attach =>
          branchNumericalObservation b sigma c rho lambda hlambda s₀ j.1)

/-- Full paired numerical independence at a specialization point. -/
def PartialPartialSchanuelConclusion
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (s₀ : ℂ) : Prop :=
  ∀ I : Finset ℕ,
    AlgebraicIndependent ℚ
      (fun j : (branchSupport I).attach =>
        branchNumericalObservation b sigma c rho lambda hlambda s₀ j.1)

/-- Conditional PP capstone. Both providers remain explicit proof arguments;
no global axiom or hidden admission is introduced. -/
theorem PARTIAL_PARTIAL_SCHANUEL
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda)
    (hGerm : PairedGermIndependenceProvider b sigma c rho lambda hlambda)
    (hSpec : PairedNumericalSpecializationProvider
      b sigma c rho lambda hrho hlambda) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ branchDomain rho ∧
      ∀ s₀ : ℂ, s₀ ∈ branchDomain rho → s₀ ∉ E →
        PartialPartialSchanuelConclusion
          b sigma c rho lambda hlambda s₀ := by
  refine ⟨hSpec.exceptional, hSpec.exceptional_countable,
    hSpec.exceptional_subset_domain, ?_⟩
  intro s₀ hs hne I
  exact hSpec.finite_specializes hGerm.paired_independent I s₀ hs hne

end NumberTheory.FrontdoorSpecialisation2.PartialPartialSchanuel
