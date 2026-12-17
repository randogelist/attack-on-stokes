import PARTIAL_SCHANUEL.ActualDomainField
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

open Filter Set Topology

noncomputable section

namespace MeromorphicOn.FunctionRing

variable {U : Set ℂ}
  [Fact (IsConnected U)] [(codiscreteWithin U).NeBot]

local notation "K" => MeromorphicOn.functionRing ℂ ℂ U

/-- Zero derivative in the meromorphic function field is exactly
codiscrete vanishing of the derivative of the chosen representative. -/
theorem meromorphicDeriv_eq_zero_iff (a : K) :
    meromorphicDeriv a = 0 ↔
      deriv (representative a) =ᶠ[codiscreteWithin U] (0 : ℂ) := by
  constructor
  · intro h
    have hg : (deriv (representative a) :
        Germ (codiscreteWithin U) ℂ) = 0 := congrArg Subtype.val h
    exact Germ.coe_eq.mp hg
  · intro h
    apply Subtype.ext
    exact Germ.coe_eq.mpr h

/-- Every meromorphic function on a nontrivial codiscrete domain has
at least one point of analyticity inside the domain. -/
theorem exists_analytic_point (f : ℂ → ℂ) (hf : MeromorphicOn f U) :
    ∃ x ∈ U, AnalyticAt ℂ f x := by
  have ha : ∀ᶠ x in codiscreteWithin U, AnalyticAt ℂ f x :=
    hf.analyticAt_mem_codiscreteWithin
  have hu : ∀ᶠ x in codiscreteWithin U, x ∈ U :=
    Filter.self_mem_codiscreteWithin U
  obtain ⟨x, hax, hux⟩ := (ha.and hu).exists
  exact ⟨x, hux, hax⟩

end MeromorphicOn.FunctionRing

end
