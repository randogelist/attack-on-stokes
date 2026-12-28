import RoyalCourtWOB.Spine.Localized

/-!
Parameter capture for the one membership query used by the obstruction.
The interpretation of formula codes, the filters of the chart orbit
and forcing soundness are data. This file constructs neither a forcing
extension nor an inner model.
-/
namespace RoyalCourtWOB.Codes

set_option autoImplicit false
noncomputable section

/-- Coordinate supports and earlier stages. A common upper bound is
needed for finitely many cuts, without a prescribed rule for picking it. -/
structure SupportClock where
  Index : Type
  before : Index → Index → Prop
  trans : ∀ i j k, before i j → before j k → before i k
  start : Nonempty Index
  upper : ∀ i j, ∃ k, before i k ∧ before j k
  uses : Vertex → Index → Prop

namespace SupportClock

variable (C : SupportClock)

def Bounded : Prop :=
  ∀ x, ∃ i, ∀ j, C.uses x j → C.before j i

def Available (xs : List Vertex) (i : C.Index) : Prop :=
  ∀ x ∈ xs, ∀ j, C.uses x j → C.before j i

/-- This sufficient criterion needs bounds on countable sequences.
The finite-stage alternative below does not require that hypothesis. -/
theorem bounded_of_countable
    (cover : ∀ x, ∃ f : ℕ → C.Index, ∀ j, C.uses x j → ∃ n, f n = j)
    (bound : ∀ f : ℕ → C.Index, ∃ i, ∀ n, C.before (f n) i) : C.Bounded := by
  intro x
  obtain ⟨f, hf⟩ := cover x
  obtain ⟨i, hi⟩ := bound f
  refine ⟨i, ?_⟩
  intro j hj
  obtain ⟨n, hn⟩ := hf j hj
  rw [← hn]
  exact hi n

theorem bounded_of_finite
    (cover : ∀ x, ∃ l : List C.Index, ∀ j, C.uses x j → j ∈ l) : C.Bounded := by
  have aux : ∀ l : List C.Index, ∃ i, ∀ j ∈ l, C.before j i := by
    intro l
    induction l with
    | nil =>
      obtain ⟨i⟩ := C.start
      exact ⟨i, by simp⟩
    | cons a l ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨i, ha, hi⟩ := C.upper a b
      refine ⟨i, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with he | hm
      · subst j
        exact ha
      · exact C.trans j b i (hb j hm) hi
  intro x
  obtain ⟨l, hl⟩ := cover x
  obtain ⟨i, hi⟩ := aux l
  exact ⟨i, fun j hj => hi j (hl j hj)⟩

theorem common_cut (h : C.Bounded) (xs : List Vertex) : ∃ i, C.Available xs i := by
  induction xs with
  | nil =>
    obtain ⟨i⟩ := C.start
    exact ⟨i, by simp [Available]⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x
    obtain ⟨b, hb⟩ := ih
    obtain ⟨i, hai, hbi⟩ := C.upper a b
    refine ⟨i, ?_⟩
    intro y hy j hj
    rcases List.mem_cons.mp hy with he | hm
    · subst y
      exact C.trans j a i (ha j hj) hai
    · exact C.trans j b i (hb y hm j hj) hbi

end SupportClock

abbrev FirstTree (S : Stage) := {T : Set Vertex // S.tree T}

def TreeDense {S : Stage} (D : Set (FirstTree S)) : Prop :=
  ∀ T : FirstTree S, ∃ U : FirstTree S, U.val ⊆ T.val ∧ U ∈ D

def treeSides {S : Stage} (T : FirstTree S) : Set (FirstTree S) :=
  {U | U.val ⊆ T.val ∨ Disjoint U.val T.val}

def treeDecisions {S : Stage} (forces : FirstTree S → Prop) : Set (FirstTree S) :=
  {T | forces T ∨ ∀ U : FirstTree S, U.val ⊆ T.val → ¬ forces U}

/-- One formula at the first stage. Genericity is restricted to coded
dense sets. Only soundness of the two kinds of decision is assumed. -/
structure FirstStageBit (S : Stage) (P : Vertex → Prop) where
  start : Nonempty (FirstTree S)
  misses : ∀ T : FirstTree S, ∀ y ∉ T.val, ∃ d : ℕ,
    ∀ z ∈ T.val, snapshot z d ≠ snapshot y d
  restrictPrefix : ∀ T : FirstTree S, ∀ y ∈ T.val, ∀ d : ℕ,
    ∃ U : FirstTree S, U.val ⊆ T.val ∧ ∀ z ∈ U.val, snapshot z d = snapshot y d
  member : Vertex → FirstTree S → Prop
  through : ∀ y, S.generic y → ∀ T, member y T → y ∈ T.val
  directed : ∀ y, S.generic y → ∀ T U, member y T → member y U →
    ∃ V : FirstTree S, member y V ∧ V.val ⊆ T.val ∧ V.val ⊆ U.val
  coded : Set (FirstTree S) → Prop
  meets : ∀ y, S.generic y → ∀ D, coded D → TreeDense D →
    ∃ T, member y T ∧ T ∈ D
  sidesCoded : ∀ T, coded (treeSides T)
  forces : FirstTree S → Prop
  monotone : ∀ T U : FirstTree S, U.val ⊆ T.val → forces T → forces U
  decisionsCoded : coded (treeDecisions forces)
  yes : ∀ y, S.generic y → ∀ T, member y T → forces T → P y
  no : ∀ y, S.generic y → ∀ T, member y T →
    (∀ U : FirstTree S, U.val ⊆ T.val → ¬ forces U) → ¬ P y

namespace FirstStageBit

variable {S : Stage} {P : Vertex → Prop} (R : FirstStageBit S P)

include R in
theorem dense_sides (T : FirstTree S) : TreeDense (treeSides T) := by
  intro U
  by_cases h : U.val ⊆ T.val
  · exact ⟨U, Set.Subset.rfl, Or.inl h⟩
  · have hx : ∃ x ∈ U.val, x ∉ T.val := by
      by_contra hn
      apply h
      intro x hu
      by_contra ht
      exact hn ⟨x, hu, ht⟩
    obtain ⟨x, hu, ht⟩ := hx
    obtain ⟨d, hd⟩ := R.misses T x ht
    obtain ⟨V, hv, he⟩ := R.restrictPrefix U x hu d
    refine ⟨V, hv, Or.inr (Set.disjoint_left.mpr ?_)⟩
    intro z hz hzt
    exact hd z hzt (he z hz)

theorem below_body {y : Vertex} (hg : S.generic y) (T : FirstTree S) (hy : y ∈ T.val) :
    ∃ U : FirstTree S, R.member y U ∧ U.val ⊆ T.val := by
  obtain ⟨U, hu, hside⟩ :=
    R.meets y hg _ (R.sidesCoded T) (R.dense_sides T)
  change U.val ⊆ T.val ∨ Disjoint U.val T.val at hside
  rcases hside with hs | hd
  · exact ⟨U, hu, hs⟩
  · exact (Set.disjoint_left.mp hd (R.through y hg U hu) hy).elim

theorem truth (y : Vertex) (hg : S.generic y) :
    P y ↔ ∃ T, R.member y T ∧ R.forces T := by
  have hd : TreeDense (treeDecisions R.forces) := by
    intro T
    by_cases h : ∃ U : FirstTree S, U.val ⊆ T.val ∧ R.forces U
    · obtain ⟨U, hu, hf⟩ := h
      exact ⟨U, hu, Or.inl hf⟩
    · exact ⟨T, Set.Subset.rfl, Or.inr (fun U hu hf => h ⟨U, hu, hf⟩)⟩
  constructor
  · intro hp
    obtain ⟨T, ht, hdec⟩ := R.meets y hg _ R.decisionsCoded hd
    change R.forces T ∨ (∀ U : FirstTree S, U.val ⊆ T.val → ¬ R.forces U) at hdec
    rcases hdec with hf | hn
    · exact ⟨T, ht, hf⟩
    · exact (R.no y hg T ht hn hp).elim
  · rintro ⟨T, ht, hf⟩
    exact R.yes y hg T ht hf

include R in
theorem branchOpen : S.BranchOpen P := by
  intro T ht y hy hg hp
  obtain ⟨U, hu, hf⟩ := (R.truth y hg).mp hp
  obtain ⟨V, hv, hvt⟩ := R.below_body hg ⟨T, ht⟩ hy
  obtain ⟨W, hw, hwu, hwv⟩ := R.directed y hg U V hu hv
  refine ⟨W.val, W.property, ?_, R.through y hg W hw, ?_⟩
  · intro z hz
    exact hvt (hwv hz)
  · intro z hz hgz
    obtain ⟨A, ha, haw⟩ := R.below_body hgz W hz
    have hau : A.val ⊆ U.val := by
      intro x hx
      exact hwu (haw hx)
    exact R.yes z hgz A ha (R.monotone U A hau hf)

end FirstStageBit

/-- The first-stage formula is exactly existence of a positive tail
condition. No ordering or positivity comparison of tail names is used. -/
structure QueryPresentation (S : Stage) (c : Vertex → Prop) where
  Condition : Vertex → Type
  tail : ∀ y, BitForcing (Condition y)
  homogeneous : ∀ y, (tail y).LocalHomogeneous
  trace : ∀ y, S.generic y → Nonempty (GenericBit (tail y) (c (S.point y)))
  first : FirstStageBit S (fun y => ∃ q, (tail y).positive q)

def QueryPresentation.support {S : Stage} {c : Vertex → Prop}
    (R : QueryPresentation S c) : TailSupport S c where
  Condition := R.Condition
  tail := R.tail
  homogeneous := R.homogeneous
  trace := R.trace
  startTree := by
    obtain ⟨T⟩ := R.first.start
    exact ⟨T.val, T.property⟩
  openSupport := R.first.branchOpen

/-- The external interpretation supplies a formula index, ordinal
parameters and finitely many real parameters for each required query. -/
abbrev QueryLanguage := ℕ → List Ordinal.{0} → List Vertex → Set ℕ → Prop

def ParamCapture (M : Z → Prop) (active : Charts → Prop) : Prop :=
  ∃ (C : SupportClock) (eval : QueryLanguage), C.Bounded ∧
    (∀ U, M (familyCode U) → Ultra U →
      ∃ (k : ℕ) (os : List Ordinal.{0}) (xs : List Vertex),
        ∀ v, readColor U v ↔ eval k os xs (positiveTests v)) ∧
    ∀ i : C.Index, ∃ D, active D ∧
      ∀ (k : ℕ) (os : List Ordinal.{0}) (xs : List Vertex), C.Available xs i →
        Nonempty (QueryPresentation D.stage (fun v => eval k os xs (positiveTests v)))

theorem ParamCapture.localReads {M : Z → Prop} {active : Charts → Prop}
    (h : ParamCapture M active) : LocalReads M active := by
  obtain ⟨C, eval, hb, hcode, stage⟩ := h
  intro U hu hU
  obtain ⟨k, os, xs, he⟩ := hcode U hu hU
  obtain ⟨i, hi⟩ := C.common_cut hb xs
  obtain ⟨D, hd, present⟩ := stage i
  obtain ⟨Q⟩ := present k os xs hi
  have hc : readColor U = (fun v => eval k os xs (positiveTests v)) :=
    funext (fun v => propext (he v))
  rw [hc]
  exact ⟨D, hd, Q.support.startTree, Q.support.open_color⟩

end
end RoyalCourtWOB.Codes
