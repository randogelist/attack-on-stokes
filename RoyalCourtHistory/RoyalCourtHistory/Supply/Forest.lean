import RoyalCourtHistory.main

/-! BX68. A forest in each component, with eventual ancestry.
An enumeration of each predecessor set can have gaps. At component m
we use the longest prefix up to m that fits in one existing path. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

structure Forest (J : Type) [LinearOrder J] where
  wf : WellFounded ((· < ·) : J → J → Prop)
  parent : ℕ → J → Option J
  lt : ∀ {m i j}, parent m j = some i → i < j
  Anc : ℕ → J → J → Prop
  anc_iff : ∀ {m i j}, Anc m i j ↔ i = j ∨ ∃ k, parent m j = some k ∧ Anc m i k
  eventually : ∀ {i j}, i < j → ∃ N : ℕ, ∀ m ≥ N, Anc m i j

variable {J : Type} [LinearOrder J]

namespace Forest
variable (f : Forest J) {m : ℕ} {i j k : J}

theorem refl (m : ℕ) (i : J) : f.Anc m i i := f.anc_iff.mpr (.inl rfl)

theorem step (h : f.parent m j = some i) : f.Anc m i j :=
  f.anc_iff.mpr (.inr ⟨i,h,f.refl m i⟩)

theorem down {P : J → Prop}
    (hp : ∀ a b, f.parent m b = some a → P b → P a) :
    f.Anc m i j → P j → P i := by
  refine f.wf.induction (C := fun b => f.Anc m i b → P b → P i) j ?_
  intro b ih hb pb
  rcases f.anc_iff.mp hb with rfl | ⟨a,ha,hi⟩
  · exact pb
  · exact ih a (f.lt ha) hi (hp a b ha pb)

theorem le (h : f.Anc m i j) : i ≤ j := by
  refine f.down (P := fun a => a ≤ j) ?_ h le_rfl
  exact fun _ _ he hk => le_trans (f.lt he).le hk

theorem trans (h : f.Anc m i j) (g : f.Anc m j k) : f.Anc m i k := by
  refine f.down (P := fun b => f.Anc m i b → f.Anc m i k) ?_ g (fun h' => h') h
  exact fun a b he hb ha => hb (f.anc_iff.mpr (.inr ⟨a,he,ha⟩))

/-- A parent-closed set containing at most one child per parent,
including the formal root, has at most one vertex at each finite depth. -/
theorem countable (m : ℕ) (P : J → Prop)
    (hp : ∀ a b, f.parent m b = some a → P b → P a)
    (hs : ∀ a b, f.parent m a = f.parent m b → P a → P b → a = b) :
    Set.Countable {i | P i} := by
  let level : ℕ → Set J := Nat.rec (motive := fun _ => Set J)
    {i | P i ∧ f.parent m i = none}
    (fun _ s => {i | P i ∧ ∃ a ∈ s, f.parent m i = some a})
  have one (n : ℕ) : (level n).Subsingleton := by
    induction n with
    | zero =>
      rintro a ⟨pa,ha⟩ b ⟨pb,hb⟩
      exact hs a b (ha.trans hb.symm) pa pb
    | succ n ih =>
      rintro a ⟨pa,i,hi,ha⟩ b ⟨pb,j,hj,hb⟩
      have e : i = j := ih hi hj
      exact hs a b (ha.trans ((congrArg some e).trans hb.symm)) pa pb
  have covers (i : J) : P i → ∃ n, i ∈ level n := by
    refine f.wf.induction (C := fun b => P b → ∃ n, b ∈ level n) i ?_
    intro b ih pb
    cases e : f.parent m b with
    | none => exact ⟨0,pb,e⟩
    | some a =>
      obtain ⟨n,ha⟩ := ih a (f.lt e) (hp a b e pb)
      exact ⟨n+1,pb,a,ha,e⟩
  refine (Set.countable_iUnion (t := level) (fun n => (one n).countable)).mono ?_
  exact fun i hi => Set.mem_iUnion.mpr (covers i hi)

end Forest

namespace ForestBuilder

private theorem prefix_bound {A : Type} [LinearOrder A] (e : A → ℕ)
    (he : Function.Injective e) (a : A) (n : ℕ) :
    ∃ b : A, ∀ i, e i < n → i ≤ b := by
  induction n with
  | zero => exact ⟨a,fun i h => (Nat.not_lt_zero (e i) h).elim⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    by_cases h : ∃ c, e c = n
    · obtain ⟨c,hc⟩ := h
      refine ⟨max b c,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k | k
      · exact le_trans (hb i k) (le_max_left _ _)
      · rw [he (k.trans hc.symm)]
        exact le_max_right _ _
    · refine ⟨b,?_⟩
      intro i hi
      exact hb i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun k => h ⟨i,k⟩))

private theorem uniform_prefix {A : Type} (e : A → ℕ) (he : Function.Injective e)
    (p : A → ℕ → Prop) (h : ∀ i, ∃ N, ∀ m ≥ N, p i m) (n : ℕ) :
    ∃ N, ∀ m ≥ N, ∀ i, e i < n → p i m := by
  induction n with
  | zero => exact ⟨0,fun _ _ i hi => (Nat.not_lt_zero (e i) hi).elim⟩
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases a : ∃ c, e c = n
    · obtain ⟨c,hc⟩ := a
      obtain ⟨M,hM⟩ := h c
      refine ⟨max N M,?_⟩
      intro m hm i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k | k
      · exact hN m (le_trans (le_max_left _ _) hm) i k
      · rw [he (k.trans hc.symm)]
        exact hM m (le_trans (le_max_right _ _) hm)
    · refine ⟨N,?_⟩
      intro m hm i hi
      exact hN m hm i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun k => a ⟨i,k⟩))

/-- A candidate parent covers a prefix when all its enumerated vertices
already lie on the path from that parent to the root. -/
private def CoversPrefix {j : J} (e : Set.Iio j → ℕ) (A : Set.Iio j → Set J) (n : ℕ) : Prop :=
  ∃ a, ∀ b : Set.Iio j, e b < n → b.val ∈ A a

private def pick {j : J} (e : Set.Iio j → ℕ) (A : Set.Iio j → Set J) (m : ℕ) :
    Option J × Set J := by
  classical
  let n := Nat.findGreatest (CoversPrefix e A) m
  exact if h : CoversPrefix e A n then
    (some (Classical.choose h).val, insert j (A (Classical.choose h)))
    else (none, {j})

private theorem pick_shape {j : J} (e : Set.Iio j → ℕ) (A : Set.Iio j → Set J) (m : ℕ) :
    pick e A m = (none,{j}) ∨
      ∃ a : Set.Iio j, pick e A m = (some a.val,insert j (A a)) := by
  classical
  let n := Nat.findGreatest (CoversPrefix e A) m
  by_cases h : CoversPrefix e A n
  · exact Or.inr ⟨Classical.choose h,dif_pos h⟩
  · exact Or.inl (dif_neg h)

private theorem pick_contains {j : J} (e : Set.Iio j → ℕ) (A : Set.Iio j → Set J)
    {m n : ℕ} (hm : n ≤ m) (h : CoversPrefix e A n) (i : Set.Iio j) (hi : e i < n) :
    i.val ∈ (pick e A m).2 := by
  classical
  let k := Nat.findGreatest (CoversPrefix e A) m
  have hk : CoversPrefix e A k := Nat.findGreatest_spec (P := CoversPrefix e A) hm h
  have hnk : n ≤ k := Nat.le_findGreatest (P := CoversPrefix e A) hm h
  have hp : pick e A m =
      (some (Classical.choose hk).val,insert j (A (Classical.choose hk))) := dif_pos hk
  rw [hp]
  exact Or.inr (Classical.choose_spec hk i (lt_of_lt_of_le hi hnk))

private def stepData (e : ∀ j : J, Set.Iio j → ℕ) (j : J)
    (prev : ∀ i : J, i < j → ℕ → Option J × Set J) (m : ℕ) : Option J × Set J :=
  pick (e j) (fun i => (prev i.val i.property m).2) m

private def nodes (wf : WellFounded ((· < ·) : J → J → Prop))
    (e : ∀ j : J, Set.Iio j → ℕ) : J → ℕ → Option J × Set J :=
  wf.fix (C := fun _ => ℕ → Option J × Set J) (stepData e)

private theorem nodes_eq (wf : WellFounded ((· < ·) : J → J → Prop))
    (e : ∀ j : J, Set.Iio j → ℕ) (j : J) (m : ℕ) :
    nodes wf e j m = pick (e j) (fun i => (nodes wf e i.val m).2) m :=
  congrFun (wf.fix_eq (C := fun _ => ℕ → Option J × Set J) (stepData e) j) m

private theorem nodes_shape (wf : WellFounded ((· < ·) : J → J → Prop))
    (e : ∀ j : J, Set.Iio j → ℕ) (j : J) (m : ℕ) :
    nodes wf e j m = (none,{j}) ∨
      ∃ a : Set.Iio j, nodes wf e j m =
        (some a.val,insert j (nodes wf e a.val m).2) := by
  rcases pick_shape (e j) (fun i => (nodes wf e i.val m).2) m with h | ⟨a,h⟩
  · exact Or.inl ((nodes_eq wf e j m).trans h)
  · exact Or.inr ⟨a,(nodes_eq wf e j m).trans h⟩

private theorem nodes_self (wf : WellFounded ((· < ·) : J → J → Prop))
    (e : ∀ j : J, Set.Iio j → ℕ) (j : J) (m : ℕ) : j ∈ (nodes wf e j m).2 := by
  rcases nodes_shape wf e j m with h | ⟨a,h⟩
  · rw [h] <;> exact rfl
  · rw [h] <;> exact Or.inl rfl

private theorem nodes_eventually (wf : WellFounded ((· < ·) : J → J → Prop))
    (e : ∀ j : J, Set.Iio j → ℕ) (he : ∀ j, Function.Injective (e j)) (j : J) :
    ∀ i, i < j → ∃ N : ℕ, ∀ m ≥ N, i ∈ (nodes wf e j m).2 := by
  refine wf.induction (C := fun b => ∀ i, i < b → ∃ N : ℕ, ∀ m ≥ N,
    i ∈ (nodes wf e b m).2) j ?_
  intro b ih i hi
  let u : Set.Iio b := ⟨i,hi⟩
  let n := e b u + 1
  obtain ⟨a,ha⟩ := prefix_bound (e b) (he b) u n
  let p (v : Set.Iio b) (m : ℕ) := v ≤ a → v.val ∈ (nodes wf e a.val m).2
  have hp (v : Set.Iio b) : ∃ N, ∀ m ≥ N, p v m := by
    by_cases h : v ≤ a
    · rcases lt_or_eq_of_le h with hv | hv
      · obtain ⟨N,hN⟩ := ih a.val a.property v.val hv
        exact ⟨N,fun m hm _ => hN m hm⟩
      · subst v
        exact ⟨0,fun m _ _ => nodes_self wf e a.val m⟩
    · exact ⟨0,fun _ _ h' => (h h').elim⟩
  obtain ⟨N,hN⟩ := uniform_prefix (e b) (he b) p hp n
  refine ⟨max N n,?_⟩
  intro m hm
  have hfit : CoversPrefix (e b) (fun v => (nodes wf e v.val m).2) n :=
    ⟨a,fun v hv => hN m (le_trans (le_max_left _ _) hm) v hv (ha v hv)⟩
  rw [nodes_eq wf e b m]
  exact pick_contains (e b) (fun v => (nodes wf e v.val m).2)
    (le_trans (le_max_right _ _) hm) hfit u (Nat.lt_succ_self _)

def assemble (wf : WellFounded ((· < ·) : J → J → Prop))
    (e : ∀ j : J, Set.Iio j → ℕ) (he : ∀ j, Function.Injective (e j)) : Forest J where
  wf := wf
  parent m j := (nodes wf e j m).1
  lt := by
    intro m i j h
    change (nodes wf e j m).1 = some i at h
    rcases nodes_shape wf e j m with hk | ⟨a,hk⟩
    · rw [hk] at h
      cases h
    · rw [hk] at h
      have ha : a.val = i := Option.some.inj h
      exact ha ▸ a.property
  Anc m i j := i ∈ (nodes wf e j m).2
  anc_iff := by
    intro m i j
    change i ∈ (nodes wf e j m).2 ↔ i = j ∨
      ∃ k, (nodes wf e j m).1 = some k ∧ i ∈ (nodes wf e k m).2
    rcases nodes_shape wf e j m with h | ⟨a,h⟩
    · rw [h]
      simp
    · rw [h]
      simp
  eventually := by
    intro i j h
    exact nodes_eventually wf e he j i h

end ForestBuilder

/-- BX68, equation (124). At no point do we assume a common enumeration
of all the stages, only separate countability below each one. -/
def makeForest [WellFoundedLT J] (hcnt : ∀ j : J, (Set.Iio j).Countable) :
    Forest J := by
  have h (j : J) : ∃ e : Set.Iio j → ℕ, Function.Injective e :=
    Set.countable_iff_exists_injective.mp (hcnt j)
  exact ForestBuilder.assemble wellFounded_lt
    (fun j => Classical.choose (h j)) (fun j => Classical.choose_spec (h j))

end
end RoyalCourtHistory.Supply
