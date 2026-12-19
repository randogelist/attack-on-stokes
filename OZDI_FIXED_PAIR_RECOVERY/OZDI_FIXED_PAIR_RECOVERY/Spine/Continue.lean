import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Filter.Cofinite

/-! Continuation of the cleared functional identity away from its finite
exceptional set. No assumption on the function values at the poles is used. -/

open Filter Topology

namespace OZDI.FixedPair

/-- Agreement on a punctured germ continues to the complement of a common
finite set of possible singularities. The origin may belong to that set. -/
theorem continue_off_finset {f g : ℂ → ℂ} (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ)
    (hg : DifferentiableOn ℂ g (↑S : Set ℂ)ᶜ)
    (h : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : Set.EqOn f g (↑S : Set ℂ)ᶜ := by
  have ho : IsOpen (↑S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  have hc : IsPreconnected (↑S : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      S.finite_toSet.countable).2
  have havoid : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ (↑S : Set ℂ)ᶜ := by
    have hfin : ((↑S : Set ℂ) \ {0}).Finite :=
      S.finite_toSet.subset (fun _ hx => hx.1)
    have hzero : (0 : ℂ) ∈ ((↑S : Set ℂ) \ {0})ᶜ := by simp
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds hzero] with z hz
    exact fun hz0 hzS => hz ⟨hzS, hz0⟩
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ({0} : Set ℂ)ᶜ := self_mem_nhdsWithin
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ᶠ w in 𝓝[({0} : Set ℂ)ᶜ] z, f w = g w :=
    eventually_eventually_nhdsWithin.mpr h
  obtain ⟨z, hz, hz0, he⟩ := (havoid.and (hne.and hnear)).exists
  rw [isClosed_singleton.isOpen_compl.nhdsWithin_eq hz0] at he
  exact (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd ho) hc hz he

/-- Any injective sampling sequence eventually avoids the exceptional set. -/
theorem continue_along {f g : ℂ → ℂ} (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ)
    (hg : DifferentiableOn ℂ g (↑S : Set ℂ)ᶜ)
    (h : f =ᶠ[𝓝[≠] (0 : ℂ)] g) {u : ℕ → ℂ} (hu : Function.Injective u) :
    ∀ᶠ n : ℕ in atTop, f (u n) = g (u n) := by
  have hu' : Tendsto u atTop cofinite := hu.tendsto_cofinite.mono_left atTop_le_cofinite
  filter_upwards [hu'.eventually S.finite_toSet.eventually_cofinite_notMem] with n hn
  exact continue_off_finset S hf hg h hn

theorem continue_nat {f g : ℂ → ℂ} (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ)
    (hg : DifferentiableOn ℂ g (↑S : Set ℂ)ᶜ)
    (h : f =ᶠ[𝓝[≠] (0 : ℂ)] g) :
    ∀ᶠ n : ℕ in atTop, f (n : ℂ) = g (n : ℂ) :=
  continue_along S hf hg h (u := fun n => (n : ℂ)) Nat.cast_injective

end OZDI.FixedPair
