import RoyalCourtWOB.Spine.History

/-!
Use the old reals themselves as the clock. Row zero stores a name and
row one a condition. Ground recursion and closure for coded relations
are external inputs. The canonical histories and decision sets follow.
-/
namespace RoyalCourtWOB

set_option autoImplicit false
noncomputable section

universe u v w

structure OldIndex (old : Family) where
  real : Set ℕ
  mem : old real

theorem OldIndex.eq_of_real {old : Family} {i j : OldIndex old}
    (h : i.real = j.real) : i = j := by
  obtain ⟨s, hs⟩ := i
  obtain ⟨t, ht⟩ := j
  change s = t at h
  subst t
  rfl

def oldOrder (old : Family) [LinearOrder (OldIndex old)] : BaseRel :=
  fun s t => ∃ (hs : old s) (ht : old t),
    (⟨s, hs⟩ : OldIndex old) ≤ ⟨t, ht⟩

variable {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}

theorem oldOrder_spec (wf : WellFounded (fun i j : OldIndex old => i < j)) :
    OrdersBase old (oldOrder old) where
  total := by
    intro s t hs ht
    rcases le_total (⟨s, hs⟩ : OldIndex old) ⟨t, ht⟩ with h | h
    · exact Or.inl ⟨hs, ht, h⟩
    · exact Or.inr ⟨ht, hs, h⟩
  antisymm := by
    rintro s t hs ht ⟨_, _, h⟩ ⟨_, _, g⟩
    exact congrArg OldIndex.real (le_antisymm h g)
  trans := by
    rintro s t u hs ht hu ⟨_, _, h⟩ ⟨_, _, g⟩
    exact ⟨hs, hu, le_trans h g⟩
  least := by
    rintro C hc ⟨s, hs⟩
    have aux : ∀ i : OldIndex old, C i.real →
        ∃ a, C a ∧ ∀ b, C b → oldOrder old a b := by
      intro i
      refine wf.induction (C := fun k => C k.real →
        ∃ a, C a ∧ ∀ b, C b → oldOrder old a b) i ?_
      intro k ih hk
      by_cases h : ∃ j : OldIndex old, j < k ∧ C j.real
      · obtain ⟨j, hj, hm⟩ := h
        exact ih j hj hm
      · refine ⟨k.real, hk, ?_⟩
        intro b hb
        have hle : k ≤ (⟨b, hc b hb⟩ : OldIndex old) :=
          le_of_not_gt (fun hlt => h ⟨⟨b, hc b hb⟩, hlt, hb⟩)
        exact ⟨k.mem, hc b hb, hle⟩
    exact aux ⟨s, hc s hs⟩ hs

def pairRows (s t : Set ℕ) : Set ℕ :=
  rowCode (fun n => if n = 0 then s else t)

theorem pairRows_inj {s t a b : Set ℕ} (h : pairRows s t = pairRows a b) :
    s = a ∧ t = b := by
  have hr := congrArg rowAt h
  unfold pairRows at hr
  rw [rowAt_code, rowAt_code] at hr
  exact ⟨congrFun hr 0, congrFun hr 1⟩

/-- Individual codes have total decoders with arbitrary defaults for
invalid inputs. There is no supplied enumeration of the requests. -/
structure RequestCodes (old : Family) [LinearOrder (OldIndex old)]
    (Q : Type v) (N : Type w) where
  wf : WellFounded (fun i j : OldIndex old => i < j)
  name : N → OldIndex old
  cond : Q → OldIndex old
  readName : Set ℕ → N
  readCond : Set ℕ → Q
  read_name : ∀ a, readName (name a).real = a
  read_cond : ∀ p, readCond (cond p).real = p
  join : ∀ s t, old s → old t → old (pairRows s t)

namespace RequestCodes

variable (R : RequestCodes old Q N)

def agenda : Agenda (OldIndex old) Q N where
  wf := R.wf
  task i := (R.readName (rowAt i.real 0), R.readCond (rowAt i.real 1))
  covers := by
    intro a p
    let s := R.name a
    let t := R.cond p
    refine ⟨⟨pairRows s.real t.real, R.join _ _ s.mem t.mem⟩, ?_⟩
    change (R.readName (rowAt (pairRows s.real t.real) 0),
      R.readCond (rowAt (pairRows s.real t.real) 1)) = (a, p)
    unfold pairRows
    rw [rowAt_code]
    exact Prod.ext (R.read_name a) (R.read_cond p)

/-- Test solvability before taking any diagonal or running the recursion. -/
def requests (P : DigitOrder Q N) : Family :=
  fun z => ∃ (i : OldIndex old) (s : Set ℕ), pairRows i.real s = z ∧
    old s ∧ P.solves (R.agenda.task i).1 (R.agenda.task i).2 s

theorem requests_iff (P : DigitOrder Q N) (i : OldIndex old) (s : Set ℕ) :
    R.requests P (pairRows i.real s) ↔
      old s ∧ P.solves (R.agenda.task i).1 (R.agenda.task i).2 s := by
  constructor
  · rintro ⟨j, t, he, ht⟩
    obtain ⟨hi, hs⟩ := pairRows_inj he
    have hj : j = i := OldIndex.eq_of_real hi
    subst j
    subst t
    exact ht
  · exact fun h => ⟨i, s, rfl, h⟩

end RequestCodes

namespace GroundRows

def rowGraph (T : OldIndex old → Set ℕ) : Family :=
  fun z => ∃ i : OldIndex old, pairRows i.real (T i) = z

theorem graph_iff (T : OldIndex old → Set ℕ) (i : OldIndex old) (s : Set ℕ) :
    rowGraph T (pairRows i.real s) ↔ T i = s := by
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨hi, hs⟩ := pairRows_inj h
    have he : j = i := OldIndex.eq_of_real hi
    subst j
    exact hs
  · exact fun h => ⟨i, congrArg (pairRows i.real) h⟩

def image (old : Family) (B : Family) : Family :=
  fun s => ∃ i : OldIndex old, B (pairRows i.real s)

theorem image_graph (T : OldIndex old → Set ℕ) :
    image old (rowGraph T) = levelBase T := by
  funext s
  apply propext
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (graph_iff T i s).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (graph_iff T i s).mpr hi⟩

def fetch (B : Family) {i : OldIndex old} :
    Option {j : OldIndex old // j < i} → Set ℕ
  | none => Set.univ
  | some j => {n | ∃ s, B (pairRows j.val.real s) ∧ n ∈ s}

theorem fetch_graph (T : OldIndex old → Set ℕ) {i : OldIndex old}
    (e : Option {j : OldIndex old // j < i}) :
    fetch (rowGraph T) (i := i) e = GroundDiagonal.entrySet (i := i) (fun j _ => T j) e := by
  cases e with
  | none => rfl
  | some j =>
    ext n
    change (∃ s, rowGraph T (pairRows j.val.real s) ∧ n ∈ s) ↔ n ∈ T j.val
    constructor
    · rintro ⟨s, hs, hn⟩
      rw [(graph_iff T j.val s).mp hs]
      exact hn
    · intro hn
      exact ⟨T j.val, (graph_iff T j.val _).mpr rfl, hn⟩

/-- Ground recursion for arbitrary coded relations between the current
index and a candidate. The rule need not have an eligible candidate. -/
def Recursion (old : Family) [LinearOrder (OldIndex old)] (ground : Family → Prop) : Prop :=
  ∀ B, ground B → ∃ T : OldIndex old → Set ℕ, ground (rowGraph T) ∧
    ∀ i, T i = firstSet (oldOrder old) (fun s =>
      old s ∧ s.Infinite ∧ (∀ j, j < i → AlmostSubset s (T j)) ∧ B (pairRows i.real s))

theorem canonical_graph {ground : Family → Prop} (R : RequestCodes old Q N)
    (P : DigitOrder Q N) (recursion : Recursion old ground)
    (req : ground (R.requests P)) :
    ground (rowGraph (R.agenda.levels P old (oldOrder old))) := by
  obtain ⟨T, ht, he⟩ := recursion _ req
  have step : ∀ i, T i =
      R.agenda.pick P old (oldOrder old) i (fun j _ => T j) := by
    intro i
    refine (he i).trans ?_
    unfold Agenda.pick
    apply congrArg (firstSet (oldOrder old))
    funext s
    apply propext
    unfold Agenda.eligible
    rw [R.requests_iff P i s]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.1, h.2.2.2⟩⟩
  have hT : T = R.agenda.levels P old (oldOrder old) := by
    funext i
    refine R.wf.induction (C := fun j => T j = R.agenda.levels P old (oldOrder old) j) i ?_
    intro j ih
    have hp : (fun k (_ : k < j) => T k) =
        (fun k (_ : k < j) => R.agenda.levels P old (oldOrder old) k) := by
      funext k hk
      exact ih k hk
    rw [step j, hp]
    exact (R.agenda.levels_eq P old (oldOrder old) j).symm
  rw [← hT]
  exact ht

end GroundRows

/-- Uniform ground predicates. The closure under existential projection
uses one coded relation, with no union of externally chosen codes. -/
def DecisionLanguage (P : DigitOrder Q N) (G : DigitInterpretation P)
    (ground : Family → Prop) : Prop :=
  ∃ (digit : (Q → Set ℕ → ℕ → Prop) → Prop) (test : (Q → Set ℕ → Prop) → Prop),
    (∀ a b, digit (fun q _ n => P.bit q a n b)) ∧
    (∀ φ, digit φ → test (fun q s => ∀ n ∈ s, φ q s n)) ∧
    (∀ φ ψ, test φ → test ψ → test (fun q s => φ q s ∨ ψ q s)) ∧
    ∀ B φ, ground B → test φ → G.coded {q | ∃ s, B s ∧ φ q s}

theorem DecisionLanguage.coded {P : DigitOrder Q N} {G : DigitInterpretation P}
    {ground : Family → Prop} (h : DecisionLanguage P G ground)
    {κ : Type u} (T : κ → Set ℕ) (ht : ground (levelBase T)) (a : N) :
    G.coded (decisionSet P T a) := by
  obtain ⟨digit, test, bits, allIn, disj, project⟩ := h
  let φ := fun (q : Q) (s : Set ℕ) => P.fixedOn q a s false ∨ P.fixedOn q a s true
  have hφ : test φ := disj _ _ (allIn _ (bits a false)) (allIn _ (bits a true))
  have he : decisionSet P T a = {q | ∃ s, levelBase T s ∧ φ q s} := by
    apply Set.ext
    intro q
    change (∃ i b, P.fixedOn q a (T i) b) ↔ ∃ s, levelBase T s ∧ φ q s
    constructor
    · rintro ⟨i, b, hb⟩
      refine ⟨T i, ⟨i, rfl⟩, ?_⟩
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · rintro ⟨s, ⟨i, hi⟩, hm⟩
      subst s
      rcases hm with hf | ht'
      · exact ⟨i, false, hf⟩
      · exact ⟨i, true, ht'⟩
  rw [he]
  exact project _ _ ht hφ

namespace Codes

variable {M : Z → Prop} {R : RequestCodes old Q N} {P : DigitOrder Q N}
    {G : DigitInterpretation P} {L : InitialListings (OldIndex old)}

/-- Ground operations that interpret recursive graphs and their ranges.
No membership in the eventual inner model is included. -/
structure GroundClosure (old : Family) [LinearOrder (OldIndex old)]
    (L : InitialListings (OldIndex old)) (ground : Family → Prop) : Prop where
  diagonal : DiagonalClosed old
  recursion : GroundRows.Recursion old ground
  listed : ∀ B, ground B → ∀ i : OldIndex old,
    old (rowCode (fun n => GroundRows.fetch B (i := i) (L.entry i n)))
  projection : ∀ B, ground B → ground (GroundRows.image old B)

def GroundRules (R : RequestCodes old Q N) (P : DigitOrder Q N)
    (G : DigitInterpretation P) (L : InitialListings (OldIndex old)) : Prop :=
  ∃ ground : Family → Prop, GroundClosure old L ground ∧
    ground (R.requests P) ∧ DecisionLanguage P G ground

theorem GroundRules.derived (d : GroundRules R P G L) :
    DiagonalClosed old ∧ R.agenda.CodedHistory P old (oldOrder old) L ∧
      ∀ a, G.coded (decisionSet P (R.agenda.levels P old (oldOrder old)) a) := by
  obtain ⟨ground, cl, req, lang⟩ := d
  let T := R.agenda.levels P old (oldOrder old)
  have hg : ground (GroundRows.rowGraph T) := GroundRows.canonical_graph R P cl.recursion req
  have hb : ground (levelBase T) := by
    rw [← GroundRows.image_graph T]
    exact cl.projection _ hg
  refine ⟨cl.diagonal, ?_, lang.coded T hb⟩
  intro i
  have ht := cl.listed _ hg i
  have he : (fun n => GroundRows.fetch (GroundRows.rowGraph T) (i := i) (L.entry i n)) =
      (fun n => GroundDiagonal.entrySet (i := i) (fun j _ => T j) (L.entry i n)) := by
    funext n
    exact GroundRows.fetch_graph T (i := i) (L.entry i n)
  rw [he] at ht
  exact ht

theorem GroundRules.schedule (d : GroundRules R P G L) (thin : P.Thinning old) :
    Scheduled R.agenda P old (oldOrder old) G := by
  obtain ⟨hd, hh, hc⟩ := d.derived
  exact ⟨oldOrder_spec R.wf,
    R.agenda.prefixClosure_of_codes P old (oldOrder old) L hd hh, thin, hc⟩

theorem GroundRules.meets (d : GroundRules R P G L) (thin : P.Thinning old) (a : N) :
    ∃ q, q ∈ G.generic ∧ q ∈ decisionSet P (R.agenda.levels P old (oldOrder old)) a := by
  have s := d.schedule thin
  exact G.meets _ (s.coded a)
    (R.agenda.dense_decisionSet P old (oldOrder old) s.order s.diagonals thin a)

theorem GroundRules.agendaModel (d : GroundRules R P G L)
    (range_mem : M (familyCode (levelBase (R.agenda.levels P old (oldOrder old)))))
    (order_mem : M (orderCode (levelBase (R.agenda.levels P old (oldOrder old))) (oldOrder old))) :
    AgendaModel M R.agenda P old (oldOrder old) G L := by
  obtain ⟨hd, hh, hc⟩ := d.derived
  exact ⟨oldOrder_spec R.wf, hd, hh, hc, range_mem, order_mem⟩

end Codes
end
end RoyalCourtWOB
