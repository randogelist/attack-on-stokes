import PARTIAL_SCHANUEL.Specialization_uncompiled

/-!
Conditional source assembly for PARTIAL_SCHANUEL.

All unresolved analytic/Ax and specialization results remain explicit
provider arguments. No research axiom, sorry, or admit is introduced.
This file is prepared source only and has not been compiled.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.Frontdoor
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The finite numerical PARTIAL_SCHANUEL conclusion, together with
simultaneous rational linear independence of the branch values. -/
def PartialSchanuelConclusion
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma)
    (rho lambda : ℝ) (hlambda : 0 < lambda)
    (s₀ : ℂ) : Prop :=
  (∀ I : Finset ℕ, I.Nonempty →
    FinitePartialSchanuelBound b sigma c rho lambda hlambda s₀ I) ∧
  (∀ I : Finset ℕ,
    LinearIndependent ℚ
      (fun k : I => branchFunction b sigma c rho lambda hlambda k.1 s₀))

/-- Prepared conditional theorem. The two providers are explicit proof
arguments and must be discharged before any unconditional endpoint claim. -/
theorem PARTIAL_SCHANUEL
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda)
    (hAx : AxFiniteObservationProvider b sigma c hb rho lambda hrho hlambda)
    (hSpec : NumericalSpecializationProvider b sigma c rho lambda hrho hlambda) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ branchDomain rho ∧
      ∀ s₀ : ℂ, s₀ ∈ branchDomain rho → s₀ ∉ E →
        PartialSchanuelConclusion b sigma c rho lambda hlambda s₀ := by
  refine ⟨hSpec.exceptional, hSpec.exceptional_countable,
    hSpec.exceptional_subset_domain, ?_⟩
  intro s₀ hdomain hs
  constructor
  · intro I hI
    obtain ⟨J, hJsub, hJcard, hJind⟩ := hAx.finite_bound I hI
    exact ⟨J, hJsub, hJcard,
      hSpec.finite_specializes I J hJsub hI hJcard hJind s₀ hdomain hs⟩
  · intro I
    exact hSpec.rational_independence I s₀ hdomain hs

/-- The finite PARTIAL_SCHANUEL bounds give arbitrarily large finite
algebraically independent subfamilies. Since the total observation family
is countable, this is the formal finite-rank content of the aleph-zero
transcendence-degree conclusion. -/
theorem PARTIAL_SCHANUEL_unbounded_finite_rank
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (s₀ : ℂ)
    (h : PartialSchanuelConclusion b sigma c rho lambda hlambda s₀) :
    ∀ n : ℕ,
      ∃ J : Finset (Nat ⊕ Nat),
        n ≤ J.card ∧
        AlgebraicIndependent ℚ
          (fun j : J.attach =>
            branchNumericalObservation b sigma c rho lambda hlambda s₀ j.1) := by
  intro n
  let I : Finset ℕ := Finset.range (n + 1)
  have hI : I.Nonempty := by
    refine ⟨0, ?_⟩
    simp [I]
  obtain ⟨J, hJsub, hJcard, hJind⟩ := h.1 I hI
  have hIcard : I.card = n + 1 := by simp [I]
  rw [hIcard] at hJcard
  exact ⟨J, by omega, hJind⟩

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end
