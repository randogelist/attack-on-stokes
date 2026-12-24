import Mathlib.Tactic
namespace IsingMatching
theorem PC31_LAST_EXIT_INDEX (inside : ℕ → Prop) (n : ℕ)
    (hstart : inside 0) (hend : ¬ inside n) :
    ∃ j : ℕ, j < n ∧ inside j ∧
      ∀ i, j < i → i ≤ n → ¬ inside i := by
  classical
  induction n with
  | zero => exact (hend hstart).elim
  | succ n ih =>
    by_cases hn : inside n
    · refine ⟨n, Nat.lt_succ_self n, hn, ?_⟩
      intro i hi hin
      have he : i = n + 1 := by omega
      subst i
      exact hend
    · obtain ⟨j, hj, hjin, hs⟩ := ih hn
      refine ⟨j, by omega, hjin, ?_⟩
      intro i hi hin
      by_cases hil : i ≤ n
      · exact hs i hi hil
      · have he : i = n + 1 := by omega
        subst i
        exact hend

variable {V : Type*} [DecidableEq V]
def pc31ClusterSupport (E : Finset (V × V)) (S K : Finset V) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S ∧ (e.1 ∈ K ∨ e.2 ∈ K)
def pc31ExteriorSupport (E : Finset (V × V)) (K : Finset V) :=
  E.filter fun e => e.1 ∉ K ∧ e.2 ∉ K
theorem PC31_CLUSTER_EXTERIOR_DISJOINT (E : Finset (V × V)) (S K : Finset V) :
    Disjoint (pc31ClusterSupport E S K) (pc31ExteriorSupport E K) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have hc := (Finset.mem_filter.mp he).2
  have hx := (Finset.mem_filter.mp hf).2
  rcases hc.2.2 with h | h
  · exact hx.1 h
  · exact hx.2 h
theorem PC31_EXIT_SUPPORT_DISJOINT (E : Finset (V × V)) (S K : Finset V)
    (e : V × V) (he : (e.1 ∈ K ∧ e.2 ∉ S) ∨ (e.2 ∈ K ∧ e.1 ∉ S)) :
    Disjoint (pc31ClusterSupport E S K) {e} ∧
    Disjoint (pc31ExteriorSupport E K) {e} := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    have h : a = e := Finset.mem_singleton.mp hb
    subst a
    have hc := (Finset.mem_filter.mp ha).2
    rcases he with he | he
    · exact he.2 hc.2.1
    · exact he.2 hc.1
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    have h : a = e := Finset.mem_singleton.mp hb
    subst a
    have hc := (Finset.mem_filter.mp ha).2
    rcases he with he | he
    · exact hc.1 he.1
    · exact hc.2 he.1
end IsingMatching
