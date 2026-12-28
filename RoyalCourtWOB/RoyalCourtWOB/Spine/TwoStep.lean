import RoyalCourtWOB.Spine.Cones

/-!
One bit of a two-step forcing argument. A condition carries a positive
predicate. A negative decision means that no refinement is positive.
First-stage localization of names, local tail cone isomorphisms and a
generic interpretation of a bit name are inputs to this reduction.
-/

namespace RoyalCourtWOB

set_option autoImplicit false

structure BitForcing (Q : Type) where
  stronger : Q → Q → Prop
  refl : ∀ p, stronger p p
  trans : ∀ r q p, stronger r q → stronger q p → stronger r p
  positive : Q → Prop
  persist : ∀ r p, stronger r p → positive p → positive r

namespace BitForcing

variable {Q : Type} (F : BitForcing Q)

def vote (p : Q) : Bool → Prop
  | true => F.positive p
  | false => ∀ r, F.stronger r p → ¬ F.positive r

def Dense (D : Set Q) : Prop :=
  ∀ p, ∃ r, F.stronger r p ∧ r ∈ D

theorem dense_decisions : F.Dense {p | ∃ b, F.vote p b} := by
  intro p
  by_cases h : ∃ r, F.stronger r p ∧ F.positive r
  · obtain ⟨r, hr, hp⟩ := h
    exact ⟨r, hr, ⟨true, hp⟩⟩
  · refine ⟨p, F.refl p, ⟨false, ?_⟩⟩
    intro r hr hp
    exact h ⟨r, hr, hp⟩

theorem refine_vote (r p : Q) (hr : F.stronger r p) (b : Bool)
    (hv : F.vote p b) : F.vote r b := by
  cases b with
  | false =>
    intro s hs
    exact hv s (F.trans s r p hs hr)
  | true => exact F.persist r p hr hv

theorem vote_consistent (p : Q) (b d : Bool)
    (hb : F.vote p b) (hd : F.vote p d) : b = d := by
  cases b <;> cases d
  · rfl
  · exact (hb p (F.refl p) hd).elim
  · exact (hd p (F.refl p) hb).elim
  · rfl

abbrev Cone (p : Q) := {r : Q // F.stronger r p}

/-- Local isomorphisms preserve the positive forcing predicate for the
fixed parameters. They need no extension to automorphisms of all of Q. -/
def ConeMatch (p q : Q) : Prop :=
  ∃ e : F.Cone p ≃ F.Cone q,
    (e ⟨p, F.refl p⟩).val = q ∧
    (∀ r : F.Cone p, F.positive r.val ↔ F.positive (e r).val) ∧
    ∀ r s : F.Cone p, F.stronger r.val s.val ↔ F.stronger (e r).val (e s).val

def LocalHomogeneous : Prop :=
  ∀ p q, ∃ r s, F.stronger r p ∧ F.stronger s q ∧ F.ConeMatch r s

theorem match_self (p : Q) : F.ConeMatch p p := by
  exact ⟨Equiv.refl _, rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem match_vote {p q : Q} (h : F.ConeMatch p q) (b : Bool)
    (hv : F.vote p b) : F.vote q b := by
  obtain ⟨e, he, hp, _⟩ := h
  cases b with
  | false =>
    intro s hs hpos
    obtain ⟨r, hr⟩ := e.surjective (⟨s, hs⟩ : F.Cone q)
    apply hv r.val r.property
    apply (hp r).mpr
    rw [hr]
    exact hpos
  | true =>
    have ht := (hp ⟨p, F.refl p⟩).mp hv
    rw [he] at ht
    exact ht

/-- A move here is pointwise refinement followed by local transport.
The auxiliary function records the moved condition at one argument. -/
def toLaw (h : F.LocalHomogeneous) : TailLaw Q where
  stronger := F.stronger
  symmetry f := ∀ p, ∃ r, F.stronger r p ∧ F.ConeMatch r (f p)
  vote := F.vote
  move := by
    classical
    intro p q
    obtain ⟨r, s, hr, hs, hi⟩ := h p q
    let f : Q → Q := fun z => if z = p then s else z
    have hfp : f p = s := by simp [f]
    refine ⟨f, s, ?_, ?_, hs⟩
    · intro z
      by_cases hz : z = p
      · subst z
        rw [hfp]
        exact ⟨r, hr, hi⟩
      · have hfz : f z = z := by simp [f, hz]
        rw [hfz]
        exact ⟨z, F.refl z, F.match_self z⟩
    · rw [hfp]
      exact F.refl s
  invariant := by
    intro f hf p b hv
    obtain ⟨r, hr, hi⟩ := hf p
    exact F.match_vote hi b (F.refine_vote r p hr b hv)
  monotone := F.refine_vote
  consistent := F.vote_consistent

end BitForcing

/-- The value of the bit name is membership of some marked condition in
the designated filter. Genericity concerns only internal dense sets.
Marked conditions refine densely below every positive condition. -/
structure GenericBit {Q : Type} (F : BitForcing Q) (P : Prop) where
  filterSet : Set Q
  marked : Set Q
  internalSet : Set Q → Prop
  directed : ∀ p q, p ∈ filterSet → q ∈ filterSet →
    ∃ r, r ∈ filterSet ∧ F.stronger r p ∧ F.stronger r q
  meets : ∀ D, internalSet D → F.Dense D → ∃ p, p ∈ filterSet ∧ p ∈ D
  coded : internalSet {p | p ∈ marked ∨ F.vote p false}
  sound : ∀ p, p ∈ marked → F.positive p
  refineMark : ∀ p, F.positive p → ∃ r, F.stronger r p ∧ r ∈ marked
  value : P ↔ ∃ p, p ∈ filterSet ∧ p ∈ marked

theorem GenericBit.truth {Q : Type} {F : BitForcing Q} {P : Prop}
    (R : GenericBit F P) :
    ∃ p b, F.vote p b ∧ (P ↔ b = true) := by
  have hd : F.Dense {p | p ∈ R.marked ∨ F.vote p false} := by
    intro p
    obtain ⟨q, hq, hdq⟩ := F.dense_decisions p
    change ∃ b, F.vote q b at hdq
    obtain ⟨b, hb⟩ := hdq
    cases b with
    | false => exact ⟨q, hq, Or.inr hb⟩
    | true =>
      obtain ⟨r, hr, hm⟩ := R.refineMark q hb
      exact ⟨r, F.trans r q p hr hq, Or.inl hm⟩
  obtain ⟨p, hp, ht⟩ := R.meets _ R.coded hd
  change p ∈ R.marked ∨ F.vote p false at ht
  rcases ht with hm | hn
  · refine ⟨p, true, R.sound p hm, ?_⟩
    exact ⟨fun _ => rfl, fun _ => R.value.mpr ⟨p, hp, hm⟩⟩
  · refine ⟨p, false, hn, ?_⟩
    constructor
    · intro hP
      obtain ⟨q, hq, hm⟩ := R.value.mp hP
      obtain ⟨r, _, hrp, hrq⟩ := R.directed p q hp hq
      exact (hn r hrp (F.persist r q hrq (R.sound q hm))).elim
    · intro he
      cases he

/-- At any generic branch witnessing the predicate one can strengthen
the tree around that branch so all its generic branches witness it. -/
def Stage.BranchOpen (S : Stage) (P : Vertex → Prop) : Prop :=
  ∀ T, S.tree T → ∀ y ∈ T, S.generic y → P y →
    ∃ U, S.tree U ∧ U ⊆ T ∧ y ∈ U ∧ ∀ z ∈ U, S.generic z → P z

/-- Names are total condition names. Only their interpretations at
generic branches are used. Fullness supplies a name for each local
condition. No decision for the two-step order is assumed. -/
structure TwoStep (S : Stage) (c : Vertex → Prop) where
  Condition : Vertex → Type
  tail : ∀ y, BitForcing (Condition y)
  homogeneous : ∀ y, (tail y).LocalHomogeneous
  trace : ∀ y, S.generic y → Nonempty (GenericBit (tail y) (c (S.point y)))
  Name : Type
  startTree : ∃ T, S.tree T
  startName : Nonempty Name
  valAt : ∀ (_ : Name) (y : Vertex), Condition y
  full : ∀ y, S.generic y → ∀ q : Condition y, ∃ n, valAt n y = q
  orderLocal : ∀ m n, S.BranchOpen
    (fun y => (tail y).stronger (valAt m y) (valAt n y))
  positiveLocal : ∀ m, S.BranchOpen
    (fun y => (tail y).positive (valAt m y))

namespace TwoStep

variable {S : Stage} {c : Vertex → Prop} (R : TwoStep S c)

abbrev PairCondition := {p : Set Vertex × R.Name // S.tree p.1}

/-- The semantic two-step preorder refines the first tree and the
interpreted second condition on all retained generic branches. -/
def iteration : BitForcing R.PairCondition where
  stronger r p := r.val.1 ⊆ p.val.1 ∧ ∀ y ∈ r.val.1, S.generic y →
    (R.tail y).stronger (R.valAt r.val.2 y) (R.valAt p.val.2 y)
  refl := by
    intro p
    refine ⟨Set.Subset.rfl, ?_⟩
    intro y _ _
    exact (R.tail y).refl _
  trans := by
    intro r q p hr hq
    constructor
    · intro y hy
      exact hq.1 (hr.1 hy)
    · intro y hy hg
      exact (R.tail y).trans _ _ _ (hr.2 y hy hg) (hq.2 y (hr.1 hy) hg)
  positive p := ∀ y ∈ p.val.1, S.generic y → (R.tail y).positive (R.valAt p.val.2 y)
  persist := by
    intro r p hr hp y hy hg
    exact (R.tail y).persist _ _ (hr.2 y hy hg) (hp y (hr.1 hy) hg)

/-- The negative case uses two first-stage restrictions. A positive
tail extension at y can be named there. Refine first to preserve the
order statement and then to preserve positivity. The resulting pair
would contradict the original negative decision. -/
theorem specializeVote (p : R.PairCondition) (b : Bool)
    (hv : R.iteration.vote p b) (y : Vertex) (hy : y ∈ p.val.1) (hg : S.generic y) :
    (R.tail y).vote (R.valAt p.val.2 y) b := by
  cases b with
  | true => exact hv y hy hg
  | false =>
    intro q hq hp
    obtain ⟨m, hm⟩ := R.full y hg q
    subst q
    obtain ⟨U, hU, hu, hyU, ho⟩ :=
      R.orderLocal m p.val.2 p.val.1 p.property y hy hg hq
    obtain ⟨V, hV, hvu, _, hpos⟩ :=
      R.positiveLocal m U hU y hyU hg hp
    let r : R.PairCondition := ⟨(V, m), hV⟩
    have hrs : R.iteration.stronger r p := by
      constructor
      · intro z hz
        exact hu (hvu hz)
      · intro z hz hgz
        exact ho z (hvu hz) hgz
    exact hv r hrs hpos

def reading : TailReading S c where
  Condition := R.Condition
  law y := (R.tail y).toLaw (R.homogeneous y)
  truth := by
    intro y hg
    obtain ⟨g⟩ := R.trace y hg
    exact g.truth
  decision := by
    obtain ⟨T, ht⟩ := R.startTree
    obtain ⟨n⟩ := R.startName
    let p : R.PairCondition := ⟨(T, n), ht⟩
    obtain ⟨r, _, hdr⟩ := R.iteration.dense_decisions p
    change ∃ b, R.iteration.vote r b at hdr
    obtain ⟨b, hb⟩ := hdr
    refine ⟨r.val.1, b, r.property, ?_⟩
    intro y hy hg
    exact ⟨R.valAt r.val.2 y, R.specializeVote r b hb y hy hg⟩

end TwoStep

def TwoStepCaptured (M : House) (stages : Stage → Prop) : Prop :=
  ∀ c, M.color c → ∃ S, stages S ∧ Nonempty (TwoStep S c)

theorem TwoStepCaptured.captured {M : House} {stages : Stage → Prop}
    (h : TwoStepCaptured M stages) : Captured M stages := by
  intro c hc
  obtain ⟨S, hs, ⟨R⟩⟩ := h c hc
  exact ⟨S, hs, ⟨R.reading⟩⟩

end RoyalCourtWOB
