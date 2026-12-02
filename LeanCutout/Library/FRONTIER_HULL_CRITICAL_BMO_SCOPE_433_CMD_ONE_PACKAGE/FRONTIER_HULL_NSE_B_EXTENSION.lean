import FEF_B_POSITIVE_TIME

/-!
# Frontier stability hull → Methlib adjusted NSE-B

This module formalizes the exact logical adapter from a frontier-hull analytic
bridge to the already verified theorem
`Fefferman.ConcreteReal.AdjustedB.FEF_B_POSITIVE_TIME`.

The analytic bridge is explicit in `FrontierHullNSEBChain`.  In particular,
this file does **not** prove the critical `H^(1/2)` stability theorem, decay to
a small `L^3` seed, positive-time analyticity, or admissibility of shifted
states.  It proves that once those interfaces are supplied, the original
frontier datum has a global solution and every constructed later state is
accepted by the exact Methlib adjusted-B endpoint.
-/

set_option autoImplicit false

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- A project-level predicate intended to denote the concrete
`FRONTIER_STABILITY_HULL_{1/2}(ν)`.  The extension is parametric in this
predicate until its analytic definition is implemented in Lean. -/
abbrev FrontierPredicate :=
  PositiveViscosity realAnalysis → RInitial → Prop

/--
The exact analytic/PDE bridge required by the Methlib adjusted-B endpoint.

* `s` is a global periodic unforced solution from the original frontier datum;
* every positive threshold is eventually reached by a small periodic seed;
* every positive shift of the ancestor has the stronger `GlobalPositiveFlow`
  structure required by `PositiveTimeState`;
* every later shifted state is an admissible periodic initial datum.

This proposition is the named unresolved analytic interface.  It contains no
axiom declaration and no hidden admission.
-/
def FrontierHullNSEBChain
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) : Prop :=
  ∃ s : Solution realAnalysis,
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s ∧
    (∀ (ε : ℝ), 0 < ε →
      ∃ t : ℝ, 0 < t ∧
        SmallPeriodicSeed ε ν (shiftInitial s t)) ∧
    (∀ (t : ℝ), 0 < t →
      GlobalPositiveFlow ν (shiftInitial s t) (shiftSolution s t)) ∧
    (∀ (t τ : ℝ), 0 < t → 0 < τ →
      admissibleInitial realAnalysis .periodic
        (shiftInitial (shiftSolution s t) τ))

/-- A project predicate is adapted to Methlib adjusted-B when every member
supplies the exact analytic chain above. -/
def FrontierHullAdapter (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → FrontierHullNSEBChain ν u₀

/-- The original frontier datum already has a global periodic unforced
solution, directly from the first field of the analytic chain. -/
theorem original_hasGlobalSolution_of_chain
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hchain : FrontierHullNSEBChain ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) := by
  rcases hchain with ⟨s, hs, _hsmall, _hshift, _hadm⟩
  exact ⟨s, hs⟩

/-- Every threshold `ε > 0` and every additional age `τ > 0` produce a later
state accepted by the literal Methlib `PositiveTimeState` predicate and hence
by `FEF_B_POSITIVE_TIME`. -/
theorem later_state_hasGlobalSolution_of_chain
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hchain : FrontierHullNSEBChain ν u₀)
    (ε : ℝ) (hε : 0 < ε) (τ : ℝ) (hτ : 0 < τ) :
    ∃ (t : ℝ) (uLate : RInitial),
      0 < t ∧
      admissibleInitial realAnalysis .periodic uLate ∧
      PositiveTimeState ε ν uLate ∧
      hasGlobalSolution realAnalysis .periodic ν uLate
        (zeroForce realAnalysis) := by
  rcases hchain with ⟨s, _hs, hsmall, hshift, hadm⟩
  rcases hsmall ε hε with ⟨t, ht, hseed⟩
  let shifted : Solution realAnalysis := shiftSolution s t
  let uLate : RInitial := shiftInitial shifted τ
  have hpositive : PositiveTimeState ε ν uLate := by
    refine ⟨shiftInitial s t, τ, shifted, hseed, hτ, ?_, rfl⟩
    exact hshift t ht
  have hadmissible :
      admissibleInitial realAnalysis .periodic uLate := by
    exact hadm t τ ht hτ
  have hglobal :
      hasGlobalSolution realAnalysis .periodic ν uLate
        (zeroForce realAnalysis) :=
    FEF_B_POSITIVE_TIME ε ν uLate hadmissible hpositive
  exact ⟨t, uLate, ht, hadmissible, hpositive, hglobal⟩

/--
Frozen root theorem.

From a project-specific frontier-hull predicate and its explicit analytic
adapter, obtain:

1. a global periodic unforced solution from the original frontier datum; and
2. for every positive smallness threshold and every positive additional age,
   a concrete later state certified by the exact adjusted-B endpoint.
-/
theorem FRONTIER_HULL_NSE_B_EXTENSION
    (Hull : FrontierPredicate)
    (hAdapter : FrontierHullAdapter Hull)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hHull : Hull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  have hchain : FrontierHullNSEBChain ν u₀ := hAdapter ν u₀ hHull
  constructor
  · exact original_hasGlobalSolution_of_chain ν u₀ hchain
  · intro ε hε τ hτ
    exact later_state_hasGlobalSolution_of_chain ν u₀ hchain ε hε τ hτ

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
