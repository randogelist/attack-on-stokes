import BTierLeanTreeMirror.MMSM.Core

/-!
# Canonical fixed-law action route

This module manually merges the former E4 action implementation at its exact
logical boundary.  The native cutoff criterion and fixed-law estimate remain
analytical inputs; the theorem performs only their measure-theoretic assembly.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u

/-- The action-route contract at one dimension/domain/viscosity.  `B m n a`
is the measurable finite-cutoff action at test horizon `m`, cutoff `n`, and
datum `a`. -/
def ActionRoute {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model D) : Prop :=
  ∃ B : Nat → Nat → D → ℝ≥0∞,
    (∀ m n, Measurable (B m n)) ∧
    M.regularᶜ ⊆ (⋃ m, {a | (⨆ n, B m n a) = ∞}) ∧
    (∀ m, μ {a | (⨆ n, B m n a) = ∞} = 0) ∧
    μ (M.regular \ M.admitted) = 0

/-- Close one MMSM cell from the physical-action route. -/
theorem frontier_of_actions {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (hA : MeasurableSet M.admitted)
    (hs : M.admitted ⊆ M.regular)
    (h : ActionRoute μ M) : FrontierAt μ M := by
  obtain ⟨B, _, hbreak, hnull, hlift⟩ := h
  have hb : μ M.regularᶜ = 0 :=
    measure_mono_null hbreak (measure_iUnion_null hnull)
  have hdiff : μ ((Set.univ : Set D) \ M.regular) = 0 := by
    have heq : (Set.univ : Set D) \ M.regular = M.regularᶜ := by
      ext a
      simp
    rw [heq]
    exact hb
  have hreg : μ M.regular = 1 :=
    full_of_null_gap μ measure_univ hdiff
  exact ⟨hA, hs, full_of_null_gap μ hreg hlift⟩

end BTierLeanTreeMirror.MMSM
