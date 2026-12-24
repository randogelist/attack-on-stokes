import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.supplication_03.FiniteRectangleFusion
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-! CS04: simultaneous finite scheduling and recursive binary levels.
Prepared source; no native verification. The generic construction receives
a countable schedule and the ordinary no-isolated-point property. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open Set Function Topology TopologicalSpace Filter
open scoped ENNReal Topology

structure RCClosedRelation (X : Type*) [TopologicalSpace X] where
  arity : ℕ
  bad : Set (Fin arity → X)
  closed : IsClosed bad
  emptyInterior : interior bad = ∅

/-- Transport the already prepared rectangle refinement to any finite node type. -/
theorem cs04_refine_rectangle_on {X J : Type*} [TopologicalSpace X] [Finite J]
    (R : RCClosedRelation X) (j : Fin R.arity ↪ J) (U : J → Set X)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty) :
    ∃ V : J → Set X,
      (∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ U i) ∧
      ∀ t : Fin R.arity → X, (∀ a, t a ∈ V (j a)) → t ∉ R.bad := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  let e := Fintype.equivFin J
  obtain ⟨W, hW, hAvoid⟩ :=
    cs04_refine_rectangle (j.trans e.toEmbedding) (fun i => U (e.symm i))
      (fun i => hU (e.symm i)) R.bad R.closed R.emptyInterior
  refine ⟨fun i => W (e i), ?_, ?_⟩
  · intro i
    simpa only [Equiv.symm_apply_apply] using hW (e i)
  · intro t ht
    let s : Fin (Fintype.card J) → X :=
      Function.extend (j.trans e.toEmbedding) t (fun i => (hW i).2.1.some)
    have hs (a : Fin R.arity) : s ((j.trans e.toEmbedding) a) = t a :=
      (j.trans e.toEmbedding).injective.extend_apply t _ a
    have hsW (i : Fin (Fintype.card J)) : s i ∈ W i := by
      by_cases h : ∃ a : Fin R.arity, (j.trans e.toEmbedding) a = i
      · obtain ⟨a, rfl⟩ := h
        rw [hs]
        exact ht a
      · change Function.extend (j.trans e.toEmbedding) t
          (fun i => (hW i).2.1.some) i ∈ W i
        rw [Function.extend_apply' _ _ _ h]
        exact (hW i).2.1.some_mem
    have h := hAvoid s hsW
    rwa [show (fun a => s ((j.trans e.toEmbedding) a)) = t from funext hs] at h

/-- A finite collection of constraints on the same level is jointly avoidable. -/
theorem cs04_refine_list_on {X J D : Type*} [TopologicalSpace X] [Finite J]
    (R : D → RCClosedRelation X) (j : ∀ d, Fin (R d).arity ↪ J)
    (L : List D) (U : J → Set X)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty) :
    ∃ V : J → Set X,
      (∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ U i) ∧
      ∀ d ∈ L, ∀ t : Fin (R d).arity → X,
        (∀ a, t a ∈ V (j d a)) → t ∉ (R d).bad := by
  induction L generalizing U with
  | nil =>
    exact ⟨U, fun i => ⟨(hU i).1, (hU i).2, Subset.rfl⟩, by simp⟩
  | cons d L ih =>
    obtain ⟨W, hW, hWd⟩ := cs04_refine_rectangle_on (R d) (j d) U hU
    obtain ⟨V, hV, hVL⟩ := ih W (fun i => ⟨(hW i).1, (hW i).2.1⟩)
    refine ⟨V, fun i => ⟨(hV i).1, (hV i).2.1,
      (hV i).2.2.trans (hW i).2.2⟩, ?_⟩
    intro a ha t ht
    rcases List.mem_cons.mp ha with he | ha
    · subst a
      exact hWd t (fun i => (hV (j d i)).2.2 (ht i))
    · exact hVL a ha t ht

/-- At stage N, handle every ordered injective tuple for each of the first
N+1 scheduled relations. The index type is finite even when arities vary. -/
theorem cs04_refine_schedule {X J : Type*} [TopologicalSpace X] [Finite J]
    (R : ℕ → RCClosedRelation X) (N : ℕ) (U : J → Set X)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty) :
    ∃ V : J → Set X,
      (∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ U i) ∧
      ∀ k : ℕ, k ≤ N → ∀ j : Fin (R k).arity ↪ J,
        ∀ t : Fin (R k).arity → X, (∀ a, t a ∈ V (j a)) → t ∉ (R k).bad := by
  classical
  letI (k : Fin (N + 1)) : Finite (Fin (R k.val).arity ↪ J) :=
    Finite.of_injective (fun j : Fin (R k.val).arity ↪ J => (j : Fin (R k.val).arity → J))
      (by intro a b h; ext i; exact congrFun h i)
  let D := Σ k : Fin (N + 1), Fin (R k.val).arity ↪ J
  letI : Fintype D := Fintype.ofFinite D
  let L : List D := (Finset.univ : Finset D).toList
  obtain ⟨V, hV, hA⟩ := cs04_refine_list_on
    (fun d : D => R d.1.val) (fun d : D => d.2) L U hU
  refine ⟨V, hV, ?_⟩
  intro k hk j t ht
  let d : D := ⟨⟨k, Nat.lt_succ_of_le hk⟩, j⟩
  exact hA d (by simp [L]) t ht

/-- Binary level indices use a product recursion, avoiding dependent
arithmetic on bit-packed natural numbers. -/
def RCBinaryNodes : ℕ → Type
  | 0 => Unit
  | n + 1 => RCBinaryNodes n × Bool

instance rcBinaryNodes_finite (n : ℕ) : Finite (RCBinaryNodes n) := by
  induction n with
  | zero => change Finite Unit; infer_instance
  | succ n ih =>
    letI := ih
    change Finite (RCBinaryNodes n × Bool)
    infer_instance

def rcBinaryPrefix (x : ℕ → Bool) : (n : ℕ) → RCBinaryNodes n
  | 0 => ()
  | n + 1 => (rcBinaryPrefix x n, x n)

theorem cs04_prefix_eq_of_agree {x y : ℕ → Bool} (n : ℕ)
    (h : ∀ i < n, x i = y i) : rcBinaryPrefix x n = rcBinaryPrefix y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (rcBinaryPrefix x n, x n) = (rcBinaryPrefix y n, y n)
    exact Prod.ext (ih (fun i hi => h i (Nat.lt.step hi))) (h n (Nat.lt_succ_self n))

theorem cs04_agree_of_prefix_eq {x y : ℕ → Bool} (n : ℕ)
    (h : rcBinaryPrefix x n = rcBinaryPrefix y n) :
    ∀ i < n, x i = y i := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    change (rcBinaryPrefix x n, x n) = (rcBinaryPrefix y n, y n) at h
    by_cases hn : i = n
    · subst i
      exact congrArg Prod.snd h
    · exact ih (congrArg Prod.fst h) i (by omega)

/-- For any finite injective tuple of branches, a single sufficiently late
level separates all of them. -/
theorem cs04_prefix_separates_tuple {m : ℕ} (x : Fin m → (ℕ → Bool))
    (hx : Injective x) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ 0 < n ∧ Injective (fun a => rcBinaryPrefix (x a) n) := by
  classical
  have hd (a b : Fin m) (h : a ≠ b) : ∃ i : ℕ, x a i ≠ x b i := by
    by_contra! hEq
    exact h (hx (funext hEq))
  let v : Fin m × Fin m → ℕ := fun ab =>
    if h : ab.1 ≠ ab.2 then Classical.choose (hd ab.1 ab.2 h) + 1 else 0
  let N := (Finset.univ : Finset (Fin m × Fin m)).sup v
  refine ⟨max N (k + 1), by omega, by omega, ?_⟩
  intro a b hab
  by_contra hne
  have hv : v (a,b) ≤ N := Finset.le_sup (Finset.mem_univ _)
  have hv' : Classical.choose (hd a b hne) + 1 ≤ N := by
    simpa only [v, dif_pos hne] using hv
  have hi : Classical.choose (hd a b hne) < max N (k + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (hv'.trans (le_max_left N (k+1)))
  exact (Classical.choose_spec (hd a b hne)) (cs04_agree_of_prefix_eq _ hab _ hi)

/-- Shrink an open patch around a point, with its closure still inside
the original open patch. -/
theorem cs04_small_open {X : Type*} [MetricSpace X] (U : Set X)
    (ho : IsOpen U) (hne : U.Nonempty) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U ∧
      Metric.ediam (closure V) ≤ ε := by
  obtain ⟨x, hx⟩ := hne
  have hr : 0 < ε / 2 := by
    rw [ENNReal.div_pos_iff]
    exact ⟨ne_of_gt hε, by simp⟩
  have hxB : x ∈ Metric.eball x (ε / 2) := Metric.mem_eball_self hr
  have hsub : ({x} : Set X) ⊆ U ∩ Metric.eball x (ε / 2) := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨hx,hxB⟩
  obtain ⟨V, hoV, hxV, hV⟩ :=
    normal_exists_closure_subset (isClosed_singleton : IsClosed ({x} : Set X))
      (ho.inter Metric.isOpen_eball) hsub
  refine ⟨V, hoV, ⟨x, hxV (by simp)⟩, fun y hy => (hV hy).1, ?_⟩
  calc
    Metric.ediam (closure V) ≤ Metric.ediam (Metric.eball x (ε / 2)) :=
      Metric.ediam_mono (fun y hy => (hV hy).2)
    _ ≤ 2 * (ε / 2) := Metric.ediam_eball_le
    _ = ε := by rw [mul_comm, ENNReal.div_mul_cancel] <;> norm_num

theorem cs04_split_open_pair {X : Type*} [TopologicalSpace X] [T2Space X]
    (U : Set X) (ho : IsOpen U) (htwo : U.Nontrivial) :
    ∃ V W : Set X, (IsOpen V ∧ V.Nonempty ∧ V ⊆ U) ∧
      (IsOpen W ∧ W.Nonempty ∧ W ⊆ U) ∧ Disjoint V W := by
  obtain ⟨x,hx,y,hy,hxy⟩ := htwo
  obtain ⟨V,W,hV,hW,hxV,hyW,hd⟩ := t2_separation hxy
  exact ⟨V ∩ U,W ∩ U,⟨hV.inter ho,⟨x,hxV,hx⟩,inter_subset_right⟩,
    ⟨hW.inter ho,⟨y,hyW,hy⟩,inter_subset_right⟩,
    hd.mono inter_subset_left inter_subset_left⟩

structure RCFusionLevel (X : Type*) [TopologicalSpace X] (n : ℕ) where
  patch : RCBinaryNodes n → Set X
  opened : ∀ i, IsOpen (patch i)
  inhabited : ∀ i, (patch i).Nonempty
  separated : Pairwise fun i j => Disjoint (closure (patch i)) (closure (patch j))

/-- A single binary step simultaneously splits, refines for all scheduled
relations and shrinks the closures. This is stronger than open-only
avoidance, because limits need not remain in the open refinement. -/
theorem cs04_fusion_next_level {X : Type*} [MetricSpace X]
    (htwo : ∀ U : Set X, IsOpen U → U.Nonempty → U.Nontrivial)
    (R : ℕ → RCClosedRelation X) {n : ℕ} (L : RCFusionLevel X n)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : RCFusionLevel X (n+1),
      (∀ i : RCBinaryNodes n × Bool, closure (M.patch i) ⊆ L.patch i.1) ∧
      (∀ i, Metric.ediam (closure (M.patch i)) ≤ ε) ∧
      ∀ k : ℕ, k ≤ n+1 → ∀ j : Fin (R k).arity ↪ RCBinaryNodes (n+1),
        ∀ t : Fin (R k).arity → X, (∀ a, t a ∈ closure (M.patch (j a))) →
          t ∉ (R k).bad := by
  classical
  choose A B hA hB hAB using fun i : RCBinaryNodes n =>
    cs04_split_open_pair (L.patch i) (L.opened i)
      (htwo _ (L.opened i) (L.inhabited i))
  let U : RCBinaryNodes (n+1) → Set X := fun i =>
    if i.2 then B i.1 else A i.1
  have hU (i : RCBinaryNodes n × Bool) :
      IsOpen (U i) ∧ (U i).Nonempty ∧ U i ⊆ L.patch i.1 := by
    rcases i with ⟨i,b⟩
    cases b
    · simpa [U] using hA i
    · simpa [U] using hB i
  have hdU : Pairwise fun i j : RCBinaryNodes (n+1) => Disjoint (U i) (U j) := by
    intro i j hij
    change RCBinaryNodes n × Bool at i j
    rcases i with ⟨i,b⟩
    rcases j with ⟨j,c⟩
    by_cases hp : i = j
    · subst j
      cases b <;> cases c
      · exact (hij rfl).elim
      · simpa [U] using hAB i
      · simpa [U] using (hAB i).symm
      · exact (hij rfl).elim
    · exact (L.separated hp).mono
        ((hU (i,b)).2.2.trans subset_closure)
        ((hU (j,c)).2.2.trans subset_closure)
  obtain ⟨W,hW,hAvoid⟩ :=
    cs04_refine_schedule R (n+1) U (fun i => ⟨(hU i).1,(hU i).2.1⟩)
  choose V hV using fun i : RCBinaryNodes (n+1) =>
    cs04_small_open (W i) (hW i).1 (hW i).2.1 hε
  have hsub (i : RCBinaryNodes (n+1)) : closure (V i) ⊆ U i :=
    (hV i).2.2.1.trans (hW i).2.2
  let M : RCFusionLevel X (n+1) :=
    ⟨V,fun i => (hV i).1,fun i => (hV i).2.1,
      fun i j hij => (hdU hij).mono (hsub i) (hsub j)⟩
  refine ⟨M,fun i => (hsub i).trans (hU i).2.2,
    fun i => (hV i).2.2.2, ?_⟩
  intro k hk j t ht
  exact hAvoid k hk j t (fun a => (hV (j a)).2.2.1 (ht a))

/-- Dependent recursion builds all levels. No infinite fusion conclusion is
asserted until the branch-limit and finite-support adapters are supplied. -/
theorem cs04_fusion_levels {X : Type*} [MetricSpace X] [Nonempty X]
    (htwo : ∀ U : Set X, IsOpen U → U.Nonempty → U.Nontrivial)
    (R : ℕ → RCClosedRelation X) (ε : ℕ → ℝ≥0∞) (hε : ∀ n, 0 < ε n) :
    ∃ L : ∀ n, RCFusionLevel X n,
      (∀ n (i : RCBinaryNodes n × Bool),
        closure ((L (n+1)).patch i) ⊆ (L n).patch i.1) ∧
      (∀ n i, Metric.ediam (closure ((L (n+1)).patch i)) ≤ ε n) ∧
      ∀ n k : ℕ, k ≤ n+1 → ∀ j : Fin (R k).arity ↪ RCBinaryNodes (n+1),
        ∀ t : Fin (R k).arity → X, (∀ a, t a ∈ closure ((L (n+1)).patch (j a))) →
          t ∉ (R k).bad := by
  classical
  letI : Subsingleton (RCBinaryNodes 0) := by
    change Subsingleton Unit
    infer_instance
  let L0 : RCFusionLevel X 0 := ⟨fun _ => univ,fun _ => isOpen_univ,
    fun _ => univ_nonempty,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  let step (n : ℕ) (L : RCFusionLevel X n) :=
    (cs04_fusion_next_level htwo R L (hε n)).choose
  let L : ∀ n, RCFusionLevel X n := Nat.rec L0 step
  have hs (n : ℕ) := (cs04_fusion_next_level htwo R (L n) (hε n)).choose_spec
  refine ⟨L, ?_, ?_, ?_⟩
  · intro n i
    exact (hs n).1 i
  · intro n i
    exact (hs n).2.1 i
  · intro n k hk j t ht
    exact (hs n).2.2 k hk j t ht

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
