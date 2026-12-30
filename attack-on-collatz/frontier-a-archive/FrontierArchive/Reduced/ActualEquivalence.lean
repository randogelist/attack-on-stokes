import Std

namespace CollatzDaggerActual

/-- The ordinary, unaccelerated Collatz map. -/
def C (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iter : Nat -> Nat -> Nat
  | 0, n => n
  | k + 1, n => iter k (C n)

def S (t : Nat) : Nat := 32 * t + 23

def ReachesOne (n : Nat) : Prop :=
  Exists fun k => iter k n = 1

def Collatz : Prop :=
  forall n, 0 < n -> ReachesOne n

def Merge (x y : Nat) : Prop :=
  Exists fun i => Exists fun j => iter i x = iter j y

def BlockIdentity : Prop :=
  forall t, iter 8 (S t) = 27 * t + 20

def InitialSegment : Prop :=
  forall t, t <= 20 -> ReachesOne (S t)

theorem iter_add (a b n : Nat) :
    iter (a + b) n = iter a (iter b n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
      change iter (a + b) (C n) = iter a (iter b (C n))
      exact ih (C n)

theorem iter_comm (a b n : Nat) :
    iter a (iter b n) = iter b (iter a n) := by
  rw [<- iter_add, <- iter_add, Nat.add_comm a b]

/-- Reaching one is forward invariant, including the 1,4,2 cycle. -/
theorem reachesOne_step {n : Nat} (h : ReachesOne n) :
    ReachesOne (C n) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
      change n = 1 at hk
      subst n
      exact Exists.intro 2 (by rfl)
  | succ k =>
      exact Exists.intro k hk

theorem reachesOne_iter (k : Nat) {n : Nat} (h : ReachesOne n) :
    ReachesOne (iter k n) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
      exact ih (n := C n) (reachesOne_step h)

theorem reachesOne_of_iter {k n : Nat} (h : ReachesOne (iter k n)) :
    ReachesOne n := by
  obtain ⟨j, hj⟩ := h
  refine Exists.intro (j + k) ?_
  rw [iter_add]
  exact hj

theorem merge_reachesOne {x y : Nat}
    (h : Merge x y) (hy : ReachesOne y) : ReachesOne x := by
  obtain ⟨i, j, hij⟩ := h
  apply reachesOne_of_iter (k := i)
  rw [hij]
  exact reachesOne_iter j hy

theorem merge_of_reachesOne {x y : Nat}
    (hx : ReachesOne x) (hy : ReachesOne y) : Merge x y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact Exists.intro i (Exists.intro j (hi.trans hj.symm))

theorem merge_iter_right {x y : Nat} (h : Merge x y) (k : Nat) :
    Merge x (iter k y) := by
  obtain ⟨i, j, hij⟩ := h
  refine Exists.intro (k + i) (Exists.intro j ?_)
  calc
    iter (k + i) x = iter k (iter i x) := iter_add k i x
    _ = iter k (iter j y) := congrArg (iter k) hij
    _ = iter j (iter k y) := iter_comm k j y

/-- A minimum in the actual positive orbit-coalescence component. -/
def NativeBadMinimum (m : Nat) : Prop :=
  And (0 < m)
    (And (Not (ReachesOne m))
      (forall y, 0 < y -> Merge m y -> m <= y))

/-- Fixed-constant root witness. Existence and size are both explicit. -/
def RootQM28 : Prop :=
  forall m, NativeBadMinimum m ->
    Exists fun t => And (Merge m (S t)) (28 * t <= m)

/-- A bounded sufficient-progression witness for every positive integer. -/
def BoundedMonks28 : Prop :=
  forall n, 0 < n ->
    Exists fun t => And (28 * t <= n) (Merge n (S t))

/-- Least natural witness, proved without a separate minimization package. -/
theorem exists_least {P : Nat -> Prop} (hex : Exists P) :
    Exists fun m => And (P m) (forall n, P n -> m <= n) := by
  classical
  have bounded : forall bound,
      (Exists fun n => And (n <= bound) (P n)) ->
      Exists fun m => And (P m) (forall n, P n -> m <= n) := by
    intro bound
    induction bound with
    | zero =>
        intro h
        obtain ⟨n, hn, hP⟩ := h
        have hz : n = 0 := Nat.eq_zero_of_le_zero hn
        subst n
        refine Exists.intro 0 (And.intro hP ?_)
        intro n _
        exact Nat.zero_le n
    | succ bound ih =>
        intro h
        by_cases hprev : Exists fun n => And (n <= bound) (P n)
        · exact ih hprev
        · obtain ⟨m, hm, hP⟩ := h
          refine Exists.intro m (And.intro hP ?_)
          intro n hn
          cases Nat.lt_or_ge n m with
          | inl hnm =>
              have hnb : n <= bound :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hnm hm)
              exact False.elim (hprev (Exists.intro n (And.intro hnb hn)))
          | inr hmn => exact hmn
  obtain ⟨n, hn⟩ := hex
  exact bounded n (Exists.intro n (And.intro (Nat.le_refl n) hn))

theorem not_collatz_has_native_bad_minimum (h : Not Collatz) :
    Exists NativeBadMinimum := by
  classical
  have hex : Exists fun n => And (0 < n) (Not (ReachesOne n)) := by
    apply Classical.byContradiction
    intro hnone
    apply h
    intro n hn
    apply Classical.byContradiction
    intro hbad
    exact hnone (Exists.intro n (And.intro hn hbad))
  obtain ⟨m, hm, hmin⟩ := exists_least hex
  refine Exists.intro m (And.intro hm.1 (And.intro hm.2 ?_))
  intro y hy hmerge
  apply hmin y
  refine And.intro hy ?_
  intro hgood
  exact hm.2 (merge_reachesOne hmerge hgood)

theorem slope28_bound {m t : Nat}
    (hlower : 28 * t <= m) (hupper : m <= 27 * t + 20) :
    t <= 20 := by
  have hexpand : 28 * t = 27 * t + t := by
    calc
      28 * t = (27 + 1) * t := rfl
      _ = 27 * t + 1 * t := Nat.add_mul 27 1 t
      _ = 27 * t + t :=
        congrArg (fun z => 27 * t + z) (Nat.one_mul t)
  have h : 28 * t <= 27 * t + 20 := Nat.le_trans hlower hupper
  rw [hexpand] at h
  exact Nat.le_of_add_le_add_left h

theorem collatz_implies_rootQM28 (hc : Collatz) : RootQM28 := by
  intro m hm
  exact False.elim (hm.2.1 (hc m hm.1))

/-- Concrete closure: no sufficient-set or density statement is a parameter. -/
theorem rootQM28_implies_collatz
    (hblock : BlockIdentity) (hprefix : InitialSegment)
    (hq : RootQM28) : Collatz := by
  classical
  apply Classical.byContradiction
  intro hbad
  obtain ⟨m, hm⟩ := not_collatz_has_native_bad_minimum hbad
  obtain ⟨t, hmerge, hsize⟩ := hq m hm
  have hendpoint : Merge m (27 * t + 20) := by
    rw [<- hblock t]
    exact merge_iter_right hmerge 8
  have hpositive : 0 < 27 * t + 20 :=
    Nat.zero_lt_succ (27 * t + 19)
  have hupper : m <= 27 * t + 20 := hm.2.2 _ hpositive hendpoint
  have ht : t <= 20 := slope28_bound hsize hupper
  exact hm.2.1 (merge_reachesOne hmerge (hprefix t ht))

theorem collatz_iff_rootQM28
    (hblock : BlockIdentity) (hprefix : InitialSegment) :
    Collatz <-> RootQM28 := by
  exact Iff.intro collatz_implies_rootQM28
    (rootQM28_implies_collatz hblock hprefix)

theorem boundedMonks28_implies_rootQM28
    (h : BoundedMonks28) : RootQM28 := by
  intro m hm
  obtain ⟨t, ht⟩ := h m hm.1
  exact Exists.intro t (And.intro ht.2 ht.1)

theorem collatz_implies_boundedMonks28
    (hprefix : InitialSegment) (hc : Collatz) : BoundedMonks28 := by
  intro n hn
  refine Exists.intro 0 (And.intro (Nat.zero_le n) ?_)
  exact merge_of_reachesOne (hc n hn) (hprefix 0 (by decide))

theorem collatz_iff_boundedMonks28
    (hblock : BlockIdentity) (hprefix : InitialSegment) :
    Collatz <-> BoundedMonks28 := by
  refine Iff.intro (collatz_implies_boundedMonks28 hprefix) ?_
  intro h
  exact rootQM28_implies_collatz hblock hprefix
    (boundedMonks28_implies_rootQM28 h)

end CollatzDaggerActual
