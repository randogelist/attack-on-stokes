import Spine.Bridges.GGHFrechetHilbertCompletion.Reduced.Spine.Closure

/-!
Small build target for the GGH completion theorem. Its arguments record
the graph and readout laws needed from a physical model. The periodic
instantiation imports this file in the other direction.
-/

namespace AttackOnStokes.Bridges.GGHFrechetHilbertCompletion.Reduced

open Set
set_option autoImplicit false

/-- At smooth data, the raw witnesses give precisely the strict readouts.
Distinct witnesses with the same readout are allowed. -/
def smoothTraces {A W : Type*} (S : Set A) (ρ : W → A) : Set A :=
  {a | a ∈ S ∧ ∃ w, ρ w = a}

theorem main {A X W : Type*} [TopologicalSpace A]
    [UniformSpace X] [T2Space X] [CompleteSpace X]
    (D S : Set A) (ρ : W → A) (U : A → X) (J : A → A → X)
    (F : X → X) (E : A → X) (tr : X → A)
    (hD : IsOpen D) (hS : Dense S)
    (strictReadout : ∀ a ∈ S, a ∈ D ↔ ∃ w, ρ w = a)
    (hU : ContinuousOn U D) (hF : Continuous F)
    (hE : Continuous E) (ht : Continuous tr)
    (inj : Function.Injective F)
    (hit : ∀ a ∈ D, F (U a) = E a)
    (detect : ∀ u a, F u = E a → a ∈ D)
    (read : ∀ a ∈ D, tr (U a) = a)
    (hJ : ∀ a ∈ D, Continuous (J a))
    (left : ∀ a ∈ D, Function.LeftInverse tr (J a)) :
    (closure (U '' smoothTraces S ρ) = U '' D ∧ IsComplete (U '' D)) ∧
    ∀ a ∈ D, closure (J a '' S) = range (J a) ∧ IsClosed (range (J a)) := by
  have hs : smoothTraces S ρ = D ∩ S := by
    apply Set.ext
    intro a
    constructor
    · rintro ⟨ha, hw⟩
      exact ⟨(strictReadout a ha).mpr hw, ha⟩
    · rintro ⟨ha, hcore⟩
      exact ⟨hcore, (strictReadout a hcore).mp ha⟩
  have hc : IsClosed (U '' D) := by
    rw [solution_image D U F E tr inj hit detect read]
    exact isClosed_eq hF (hE.comp ht)
  rw [hs]
  exact ⟨⟨dense_image D S U hD hS hU hc, hc.isComplete⟩,
    fun a ha => tangent_image S (J a) tr hS (hJ a ha) ht (left a ha)⟩

end AttackOnStokes.Bridges.GGHFrechetHilbertCompletion.Reduced
