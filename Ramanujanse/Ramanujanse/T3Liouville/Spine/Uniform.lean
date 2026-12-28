import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Prod
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic

/-!
For a fixed radius, pass from convergence at varying restart points to a
bound independent of the cutoff. Compactness is needed only for the restart
set. No topology or compactness is required on the original data type X.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace T3Liouville

/-- In the periodic application, n represents the cutoff n + 1 and K is
the compact H¹ closure of the states obtained after a short initial interval.
The limit may depend on the restart point. -/
structure Restart (H X : Type) [TopologicalSpace H]
    (admissible : ℕ → X → Prop) (cost : ℕ → X → ℝ) where
  K : Set H
  compact : IsCompact K
  overhead : ℝ
  tail : ℕ → H → ℝ
  fixed : ∀ n : ℕ, ∃ C : ℝ, ∀ x : X, admissible n x → cost n x ≤ C
  split : ∀ (n : ℕ) (x : X), admissible n x →
    ∃ y ∈ K, cost n x ≤ overhead + tail n y
  joint : ∀ z ∈ K, ∃ L : ℝ,
    Tendsto (fun u : ℕ × H => tail u.1 u.2)
      ((atTop : Filter ℕ) ×ˢ 𝓝[K] z) (𝓝 L)

namespace Restart

variable {H X : Type} [TopologicalSpace H]
  {admissible : ℕ → X → Prop} {cost : ℕ → X → ℝ}

/-- A bound on a neighborhood at every point suffices. Compact induction
combines these bounds by taking maxima on finite unions. -/
theorem eventual_tail (h : Restart H X admissible cost) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ h.K, h.tail n y ≤ B := by
  refine h.compact.induction_on
    (p := fun s : Set H => ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ s, h.tail n y ≤ B)
    ?_ ?_ ?_ ?_
  · exact ⟨0, Filter.Eventually.of_forall fun _ _ hy => False.elim hy⟩
  · intro s t hst ht
    obtain ⟨B, hB⟩ := ht
    exact ⟨B, hB.mono fun _ hn y hy => hn y (hst hy)⟩
  · intro s t hs ht
    obtain ⟨B, hB⟩ := hs
    obtain ⟨C, hC⟩ := ht
    refine ⟨max B C, (hB.and hC).mono ?_⟩
    intro n hn y hy
    rcases hy with hy | hy
    · exact (hn.1 y hy).trans (le_max_left _ _)
    · exact (hn.2 y hy).trans (le_max_right _ _)
  · intro z hz
    obtain ⟨L, hL⟩ := h.joint z hz
    have hlt : {u : ℕ × H | h.tail u.1 u.2 < L + 1} ∈
        (atTop : Filter ℕ) ×ˢ 𝓝[h.K] z :=
      (tendsto_order.mp hL).2 (L + 1) (lt_add_one L)
    obtain ⟨U, hU, hbound⟩ := Filter.mem_prod_iff_right.mp hlt
    exact ⟨U, hU, L + 1, hbound.mono fun _ hn y hy => le_of_lt (hn y hy)⟩

private theorem bounded_prefix (h : Restart H X admissible cost) (m : ℕ) :
    ∃ C : ℝ, ∀ n < m, ∀ x : X, admissible n x → cost n x ≤ C := by
  induction m with
  | zero => exact ⟨0, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨C, hC⟩ := h.fixed m
    refine ⟨max B C, ?_⟩
    intro n hn x hx
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | heq
    · exact (hB n hlt x hx).trans (le_max_left _ _)
    · subst n
      exact (hC x hx).trans (le_max_right _ _)

/-- Uniform cost over every cutoff, including the finitely many indices
before the tail bound applies. -/
theorem uniform (h : Restart H X admissible cost) :
    ∃ C : ℝ, ∀ n x, admissible n x → cost n x ≤ C := by
  obtain ⟨B, hB⟩ := h.eventual_tail
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hB
  obtain ⟨C, hC⟩ := h.bounded_prefix m
  refine ⟨max C (h.overhead + B), ?_⟩
  intro n x hx
  rcases lt_or_ge n m with hn | hn
  · exact (hC n hn x hx).trans (le_max_left _ _)
  · obtain ⟨y, hy, hxy⟩ := h.split n x hx
    have hcost : cost n x ≤ h.overhead + B :=
      hxy.trans (add_le_add le_rfl (hm n hn y hy))
    exact hcost.trans (le_max_right _ _)

end Restart
end T3Liouville
