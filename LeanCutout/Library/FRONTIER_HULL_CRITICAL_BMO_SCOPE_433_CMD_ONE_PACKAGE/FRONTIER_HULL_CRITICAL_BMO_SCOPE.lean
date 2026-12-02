import FRONTIER_HULL_NSE_B_ENERGY_POINCARE_REALIZATION

/-!
# Structured critical H^(1/2) / BMO^(-1) scope for the frontier hull

This module does not construct periodic Sobolev or BMO^(-1) spaces.  It
formalizes the exact logical scope layer required by the frozen project goal.
The intended interpretations are supplied explicitly by predicates:

* `H12Sigma` denotes the periodic solenoidal H^(1/2) class;
* `BMOInvSigma` denotes the periodic solenoidal BMO^(-1) class;
* `SmallH12Sigma` denotes the classical small critical ball;
* `bmoInvGauge` denotes a BMO^(-1) norm or equivalent gauge.

A `CriticalBMOScope` records the analytic embeddings, the small-data global
endpoint, and arbitrary-large frontier centers.  Combined with the already
audited `SmoothFrontierEnergyPoincareRealization`, Lean proves that:

1. every frontier-hull member lies in H^(1/2)_sigma and BMO^(-1)_sigma;
2. every frontier-hull member has a global periodic unforced solution;
3. the unified class containing the small H^(1/2) ball and the frontier hull
   has the same properties; and
4. the regular BMO^(-1) subclass contains data of arbitrarily large gauge.

No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Initial-data class on the concrete periodic real model. -/
abbrev InitialPredicate := RInitial → Prop

/-- Real-valued gauge intended to denote the periodic BMO^(-1) norm. -/
abbrev InitialGauge := RInitial → ℝ

/-- Union of the classical small critical class and a structured frontier
hull.  This is the project-level `FRONTIER_STABILITY_HULL^+`. -/
def UnifiedFrontierClass
    (Hull : FrontierPredicate) (SmallH12Sigma : InitialPredicate) :
    FrontierPredicate :=
  fun ν u₀ => SmallH12Sigma u₀ ∨ Hull ν u₀

/-- A datum is regular inside the selected BMO^(-1) class when it belongs to
that class and admits a global periodic unforced Methlib solution. -/
def RegularBMOData
    (BMOInvSigma : InitialPredicate)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) : Prop :=
  BMOInvSigma u₀ ∧
    hasGlobalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis)

/-- Explicit scope interface connecting the frontier hull to the intended
critical and Koch--Tataru spaces.

The structure is intentionally semantic: the eventual concrete torus
H^(1/2) and BMO^(-1) implementations must instantiate these fields. -/
structure CriticalBMOScope
    (Hull : FrontierPredicate)
    (H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate)
    (bmoInvGauge : InitialGauge) : Prop where
  hullMemH12 :
    ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
      Hull ν u₀ → H12Sigma u₀
  h12MemBMOInv :
    ∀ u₀ : RInitial, H12Sigma u₀ → BMOInvSigma u₀
  smallH12MemH12 :
    ∀ u₀ : RInitial, SmallH12Sigma u₀ → H12Sigma u₀
  smallH12Global :
    ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
      SmallH12Sigma u₀ →
        hasGlobalSolution realAnalysis .periodic ν u₀
          (zeroForce realAnalysis)
  arbitrarilyLargeHull :
    ∀ (ν : PositiveViscosity realAnalysis) (R : ℝ), 0 < R →
      ∃ u₀ : RInitial, Hull ν u₀ ∧ R < bmoInvGauge u₀

/-- Every member of the frontier hull belongs to the selected critical
H^(1/2) class. -/
theorem frontier_hull_subset_h12
    {Hull : FrontierPredicate}
    {H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate}
    {bmoInvGauge : InitialGauge}
    (scope : CriticalBMOScope Hull H12Sigma BMOInvSigma
      SmallH12Sigma bmoInvGauge)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hHull : Hull ν u₀) : H12Sigma u₀ := by
  exact scope.hullMemH12 ν u₀ hHull

/-- The frontier hull lies in the selected BMO^(-1) class through the
critical embedding. -/
theorem frontier_hull_subset_bmoInv
    {Hull : FrontierPredicate}
    {H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate}
    {bmoInvGauge : InitialGauge}
    (scope : CriticalBMOScope Hull H12Sigma BMOInvSigma
      SmallH12Sigma bmoInvGauge)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hHull : Hull ν u₀) : BMOInvSigma u₀ := by
  exact scope.h12MemBMOInv u₀ (scope.hullMemH12 ν u₀ hHull)

/-- The literal frontier hull is a regular BMO^(-1) subclass once its
energy--Poincare realization is supplied. -/
theorem frontier_hull_regular_bmoInv
    {Hull : FrontierPredicate}
    {H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate}
    {bmoInvGauge : InitialGauge}
    (scope : CriticalBMOScope Hull H12Sigma BMOInvSigma
      SmallH12Sigma bmoInvGauge)
    (realize : SmoothFrontierEnergyPoincareRealization Hull)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hHull : Hull ν u₀) : RegularBMOData BMOInvSigma ν u₀ := by
  constructor
  · exact scope.h12MemBMOInv u₀ (scope.hullMemH12 ν u₀ hHull)
  · exact
      (SMOOTH_FRONTIER_HULL_NSE_B_OF_ENERGY_POINCARE_REALIZATION
        Hull realize ν u₀ hHull).1

/-- The unified class contains every datum in the selected small critical
H^(1/2) class. -/
theorem small_h12_mem_unified_frontier
    (Hull : FrontierPredicate) (SmallH12Sigma : InitialPredicate)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hsmall : SmallH12Sigma u₀) :
    UnifiedFrontierClass Hull SmallH12Sigma ν u₀ := by
  exact Or.inl hsmall

/-- The unified class remains inside H^(1/2)_sigma. -/
theorem unified_frontier_subset_h12
    {Hull : FrontierPredicate}
    {H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate}
    {bmoInvGauge : InitialGauge}
    (scope : CriticalBMOScope Hull H12Sigma BMOInvSigma
      SmallH12Sigma bmoInvGauge)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hUnified : UnifiedFrontierClass Hull SmallH12Sigma ν u₀) :
    H12Sigma u₀ := by
  rcases hUnified with hsmall | hHull
  · exact scope.smallH12MemH12 u₀ hsmall
  · exact scope.hullMemH12 ν u₀ hHull

/-- The unified class remains inside BMO^(-1)_sigma. -/
theorem unified_frontier_subset_bmoInv
    {Hull : FrontierPredicate}
    {H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate}
    {bmoInvGauge : InitialGauge}
    (scope : CriticalBMOScope Hull H12Sigma BMOInvSigma
      SmallH12Sigma bmoInvGauge)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hUnified : UnifiedFrontierClass Hull SmallH12Sigma ν u₀) :
    BMOInvSigma u₀ := by
  exact scope.h12MemBMOInv u₀
    (unified_frontier_subset_h12 scope ν u₀ hUnified)

/-- The unified class has global periodic unforced solutions: the small-data
branch uses the supplied classical endpoint, and the large structured branch
uses the previously audited frontier energy--Poincare chain. -/
theorem unified_frontier_regular_bmoInv
    {Hull : FrontierPredicate}
    {H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate}
    {bmoInvGauge : InitialGauge}
    (scope : CriticalBMOScope Hull H12Sigma BMOInvSigma
      SmallH12Sigma bmoInvGauge)
    (realize : SmoothFrontierEnergyPoincareRealization Hull)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hUnified : UnifiedFrontierClass Hull SmallH12Sigma ν u₀) :
    RegularBMOData BMOInvSigma ν u₀ := by
  constructor
  · exact unified_frontier_subset_bmoInv scope ν u₀ hUnified
  · rcases hUnified with hsmall | hHull
    · exact scope.smallH12Global ν u₀ hsmall
    · exact
        (SMOOTH_FRONTIER_HULL_NSE_B_OF_ENERGY_POINCARE_REALIZATION
          Hull realize ν u₀ hHull).1

/-- The structured regular BMO^(-1) class contains data beyond every fixed
BMO^(-1) gauge radius. -/
theorem arbitrarily_large_regular_bmoInv
    {Hull : FrontierPredicate}
    {H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate}
    {bmoInvGauge : InitialGauge}
    (scope : CriticalBMOScope Hull H12Sigma BMOInvSigma
      SmallH12Sigma bmoInvGauge)
    (realize : SmoothFrontierEnergyPoincareRealization Hull)
    (ν : PositiveViscosity realAnalysis) (R : ℝ) (hR : 0 < R) :
    ∃ u₀ : RInitial,
      BMOInvSigma u₀ ∧ R < bmoInvGauge u₀ ∧
      hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) := by
  rcases scope.arbitrarilyLargeHull ν R hR with ⟨u₀, hHull, hlarge⟩
  refine ⟨u₀, ?_, hlarge, ?_⟩
  · exact scope.h12MemBMOInv u₀ (scope.hullMemH12 ν u₀ hHull)
  · exact
      (SMOOTH_FRONTIER_HULL_NSE_B_OF_ENERGY_POINCARE_REALIZATION
        Hull realize ν u₀ hHull).1

/-- Frozen scope theorem.

It simultaneously records:

* structured hull membership in H^(1/2)_sigma and BMO^(-1)_sigma;
* global regularity of that hull;
* inclusion and regularity of the classical small H^(1/2) class through the
  unified hull; and
* arbitrarily large regular data measured by the selected BMO^(-1) gauge.
-/
theorem FRONTIER_HULL_CRITICAL_BMO_SCOPE
    {Hull : FrontierPredicate}
    {H12Sigma BMOInvSigma SmallH12Sigma : InitialPredicate}
    {bmoInvGauge : InitialGauge}
    (scope : CriticalBMOScope Hull H12Sigma BMOInvSigma
      SmallH12Sigma bmoInvGauge)
    (realize : SmoothFrontierEnergyPoincareRealization Hull)
    (ν : PositiveViscosity realAnalysis) :
    (∀ u₀ : RInitial, Hull ν u₀ →
      H12Sigma u₀ ∧ RegularBMOData BMOInvSigma ν u₀) ∧
    (∀ u₀ : RInitial, UnifiedFrontierClass Hull SmallH12Sigma ν u₀ →
      H12Sigma u₀ ∧ RegularBMOData BMOInvSigma ν u₀) ∧
    (∀ R : ℝ, 0 < R →
      ∃ u₀ : RInitial,
        BMOInvSigma u₀ ∧ R < bmoInvGauge u₀ ∧
        hasGlobalSolution realAnalysis .periodic ν u₀
          (zeroForce realAnalysis)) := by
  constructor
  · intro u₀ hHull
    exact ⟨scope.hullMemH12 ν u₀ hHull,
      frontier_hull_regular_bmoInv scope realize ν u₀ hHull⟩
  · constructor
    · intro u₀ hUnified
      exact ⟨unified_frontier_subset_h12 scope ν u₀ hUnified,
        unified_frontier_regular_bmoInv scope realize ν u₀ hUnified⟩
    · intro R hR
      exact arbitrarily_large_regular_bmoInv scope realize ν R hR

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
