import Mathlib.Topology.UniformSpace.Cauchy

/-!
Topological part of the GGH graph argument. The datum space only needs a
topology. Completeness is required of the trajectory space alone.
-/

namespace AttackOnStokes.Bridges.GGHFrechetHilbertCompletion.Reduced

open Set
set_option autoImplicit false

variable {A X : Type*} [TopologicalSpace A] [UniformSpace X] [T2Space X]

/-- Recover the nonlinear image as an equalizer. The chart equations
are required only on the admitted set, and graph hits must be unique. -/
theorem solution_image (D : Set A) (U : A → X) (F : X → X) (E : A → X)
    (tr : X → A) (inj : Function.Injective F)
    (hit : ∀ a ∈ D, F (U a) = E a)
    (detect : ∀ u a, F u = E a → a ∈ D)
    (read : ∀ a ∈ D, tr (U a) = a) :
    U '' D = {u | F u = E (tr u)} := by
  apply Set.ext
  intro u
  constructor
  · rintro ⟨a, ha, rfl⟩
    change F (U a) = E (tr (U a))
    rw [read a ha]
    exact hit a ha
  · intro hu
    change F u = E (tr u) at hu
    have ha := detect u (tr u) hu
    exact ⟨tr u, ha, inj ((hit (tr u) ha).trans hu.symm)⟩

/-- Approximating inside an open domain uses continuity there alone.
This argument works without first countability or a choice of sequences. -/
theorem dense_image (D S : Set A) (U : A → X)
    (hD : IsOpen D) (hS : Dense S) (hU : ContinuousOn U D)
    (closedImage : IsClosed (U '' D)) :
    closure (U '' (D ∩ S)) = U '' D := by
  apply le_antisymm
  · refine closure_minimal ?_ closedImage
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha.1, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    have h : ContinuousWithinAt U (D ∩ S) a :=
      (hU a ha).mono inter_subset_left
    have hcl : a ∈ closure (D ∩ S) := hD.inter_closure ⟨ha, hS a⟩
    exact h.mem_closure_image hcl

/-- The trace splits the tangent lift, so its range is closed. -/
theorem tangent_image (S : Set A) (J : A → X) (tr : X → A)
    (hS : Dense S) (hJ : Continuous J) (ht : Continuous tr)
    (left : Function.LeftInverse tr J) :
    closure (J '' S) = range J ∧ IsClosed (range J) := by
  have emb := left.isClosedEmbedding ht hJ
  refine ⟨?_, emb.isClosed_range⟩
  rw [emb.closure_image_eq, hS.closure_eq, image_univ]

end AttackOnStokes.Bridges.GGHFrechetHilbertCompletion.Reduced
