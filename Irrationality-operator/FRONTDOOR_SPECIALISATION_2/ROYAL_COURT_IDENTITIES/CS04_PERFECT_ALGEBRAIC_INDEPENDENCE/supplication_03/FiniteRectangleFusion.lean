import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.supplication_01.CantorImage
import Mathlib.Topology.Constructions

/-! CS04 finite rectangle refinement. Prepared source only. The finite
avoidance step does not assert infinite fusion or final root closure. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open Set Function Topology TopologicalSpace

theorem cs04_refine_rectangle {X : Type*} [TopologicalSpace X]
    {m n : ℕ} (j : Fin n ↪ Fin m) (U : Fin m → Set X)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty)
    (Z : Set (Fin n → X)) (hZc : IsClosed Z) (hZi : interior Z = ∅) :
    ∃ V : Fin m → Set X,
      (∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ U i) ∧
      ∀ t : Fin m → X, (∀ i, t i ∈ V i) → (fun a => t (j a)) ∉ Z := by
  classical
  let R : Set (Fin n → X) := univ.pi (fun i => U (j i))
  have ho : IsOpen R := isOpen_set_pi finite_univ (fun i _ => (hU (j i)).1)
  have hn : R.Nonempty := by
    refine ⟨fun i => (hU (j i)).2.some, ?_⟩
    intro i _
    exact (hU (j i)).2.some_mem
  have hd : Dense Zᶜ := interior_eq_empty_iff_dense_compl.mp hZi
  obtain ⟨t, htR, htZ⟩ := (dense_iff_inter_open.mp hd) R ho hn
  let s : Fin m → X := Function.extend j t (fun i => (hU i).2.some)
  have hmatch (i : Fin n) : s (j i) = t i :=
    j.injective.extend_apply t (fun k => (hU k).2.some) i
  have hsU (k : Fin m) : s k ∈ U k := by
    by_cases h : ∃ i : Fin n, j i = k
    · obtain ⟨i, rfl⟩ := h
      rw [hmatch]
      exact htR i (mem_univ i)
    · change Function.extend j t (fun i => (hU i).2.some) k ∈ U k
      rw [Function.extend_apply' _ _ _ h]
      exact (hU k).2.some_mem
  let G : Set (Fin m → X) := (fun s : Fin m → X => fun i : Fin n => s (j i)) ⁻¹' Zᶜ
  have hG : IsOpen G := hZc.isOpen_compl.preimage
    (continuous_pi fun i => continuous_apply (j i))
  have hsG : s ∈ G := by
    change (fun i => s (j i)) ∈ Zᶜ
    have heq : (fun i => s (j i)) = t := funext hmatch
    rw [heq]
    exact htZ
  obtain ⟨W, hW, hWG⟩ := isOpen_pi_iff'.mp hG s hsG
  let V : Fin m → Set X := fun i => W i ∩ U i
  refine ⟨V, ?_, ?_⟩
  · intro i
    exact ⟨(hW i).1.inter (hU i).1, ⟨s i, (hW i).2, hsU i⟩, inter_subset_right⟩
  · intro v hv
    have hvW : v ∈ univ.pi W := fun i _ => (hv i).1
    exact hWG hvW

structure RCFusionConstraint (X : Type*) [TopologicalSpace X] (m : ℕ) where
  arity : ℕ
  nodes : Fin arity ↪ Fin m
  bad : Set (Fin arity → X)
  closed : IsClosed bad
  emptyInterior : interior bad = ∅

/-- Simultaneous avoidance of a finite list of relations by monotone
refinement; every earlier avoidance persists under subsequent shrinking. -/
theorem cs04_refine_finite {X : Type*} [TopologicalSpace X] {m : ℕ}
    (L : List (RCFusionConstraint X m)) (U : Fin m → Set X)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty) :
    ∃ V : Fin m → Set X,
      (∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ U i) ∧
      ∀ c ∈ L, ∀ t : Fin m → X, (∀ i, t i ∈ V i) →
        (fun a => t (c.nodes a)) ∉ c.bad := by
  induction L generalizing U with
  | nil =>
    exact ⟨U, fun i => ⟨(hU i).1, (hU i).2, Subset.rfl⟩, by simp⟩
  | cons c L ih =>
    obtain ⟨W, hW, havoid⟩ :=
      cs04_refine_rectangle c.nodes U hU c.bad c.closed c.emptyInterior
    obtain ⟨V, hV, htail⟩ := ih W (fun i => ⟨(hW i).1, (hW i).2.1⟩)
    refine ⟨V, fun i => ⟨(hV i).1, (hV i).2.1, (hV i).2.2.trans (hW i).2.2⟩, ?_⟩
    intro a ha t ht
    rcases List.mem_cons.mp ha with rfl | ha
    · exact havoid t (fun i => (hV i).2.2 (ht i))
    · exact htail a ha t ht

/-- Connect the finite-stage constraint to the actual CS03 relation packet. -/
def cs04_polynomial_constraint (K : Type*) [Field K] [Algebra K ℂ]
    (F : ℝ → NumberTheory.FrontdoorSpecialisation2.DirichletLIndex → ℂ)
    (Q : Set ℝ) (hND : RCBlockNowhereDense K F Q)
    {m n : ℕ} (j : Fin n ↪ Fin m) (hn : 0 < n)
    (p : MvPolynomial (Fin n × NumberTheory.FrontdoorSpecialisation2.DirichletLIndex) K)
    (hp : p ≠ 0) : RCFusionConstraint Q m where
  arity := n
  nodes := j
  bad := rcBlockZeroSet K F Q n p
  closed := (hND n hn p hp).1
  emptyInterior := (hND n hn p hp).2

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
