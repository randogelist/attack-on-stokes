import PARTIAL_SCHANUEL.AxBridge_uncompiled

/-!
Generic numerical specialization contract.

The provider is intended to be discharged by the analytic fact that a
nonzero holomorphic function on a connected domain has a discrete, hence
countable, zero set, followed by countability of finite rational polynomial
families. It also handles rational linear relations among the branch values.

This is an explicit proof-provider interface, not an axiom declaration.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.Frontdoor
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

/-- Simultaneous generic specialization of all finite analytic observation
subfamilies and all rational linear-independence tests. -/
structure NumericalSpecializationProvider
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (rho lambda : ℝ)
    (hrho : 0 < rho) (hlambda : 0 < lambda) where
  exceptional : Set ℂ
  exceptional_countable : exceptional.Countable
  exceptional_subset_domain : exceptional ⊆ branchDomain rho
  finite_specializes :
    ∀ (I : Finset ℕ) (J : Finset (Nat ⊕ Nat)),
      J ⊆ branchSupport I →
      I.Nonempty →
      J.card = I.card + 1 →
      AlgebraicIndependent ℂ
        (fun j : J.attach =>
          branchObservationGerm b sigma c rho lambda hlambda j.1) →
      ∀ s₀ : ℂ, s₀ ∈ branchDomain rho → s₀ ∉ exceptional →
        AlgebraicIndependent ℚ
          (fun j : J.attach =>
            branchNumericalObservation b sigma c rho lambda hlambda s₀ j.1)
  rational_independence :
    ∀ (I : Finset ℕ) (s₀ : ℂ), s₀ ∈ branchDomain rho → s₀ ∉ exceptional →
      LinearIndependent ℚ
        (fun k : I =>
          branchFunction b sigma c rho lambda hlambda k.1 s₀)

/-- The numerical finite-subfamily statement, phrased as existence of an
algebraically independent subfamily of size |I|+1 among z_k and exp(z_k).
This avoids depending on a particular transcendence-degree API. -/
def FinitePartialSchanuelBound
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma)
    (rho lambda : ℝ) (hlambda : 0 < lambda)
    (s₀ : ℂ) (I : Finset ℕ) : Prop :=
  ∃ J : Finset (Nat ⊕ Nat),
    J ⊆ branchSupport I ∧
    J.card = I.card + 1 ∧
    AlgebraicIndependent ℚ
      (fun j : J.attach =>
        branchNumericalObservation b sigma c rho lambda hlambda s₀ j.1)

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end
