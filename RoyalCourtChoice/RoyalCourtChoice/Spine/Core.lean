import Init

/-!
The choice-sensitive part of the proof. A binary color is a proposition
and agreement of colors is logical equivalence. Vertices are predicates.
The reverse map takes excluded middle as an explicit argument.
Selections here are single-valued total graphs.
-/

namespace RoyalCourtChoice
set_option autoImplicit false
universe u v

def LogicEM : Prop := ∀ p : Prop, p ∨ ¬ p

def Mixed (p q r : Prop) : Prop := ¬ ((p ↔ q) ∧ (q ↔ r))

def IsGraph {L : Type u} (I : L → Type v) (G : ∀ l, I l → Prop) : Prop :=
  ∀ l, ∃ i : I l, G l i ∧ ∀ j : I l, G l j → j = i

def HasGraph {L : Type u} (I : L → Type v) : Prop :=
  ∃ G : (∀ l, I l → Prop), IsGraph I G

def GraphAC : Prop :=
  ∀ (L : Type u) (I : L → Type v), (∀ l, Nonempty (I l)) → HasGraph I

namespace Cube
variable {J : Type v}

def top (J : Type v) : J → Prop := fun _ => True
def singleton (i : J) : J → Prop := fun j => j = i
def support (s : List J) : J → Prop := fun i => i ∈ s

def Admissible (c : (J → Prop) → Prop) : Prop :=
  ∀ x y z : J → Prop, (∀ i, Mixed (x i) (y i) (z i)) → Mixed (c x) (c y) (c z)

def Local (c : (J → Prop) → Prop) (x : J → Prop) : Prop :=
  ∃ s : List J, ∀ y : J → Prop, (∀ i, i ∈ s → (x i ↔ y i)) → (c x ↔ c y)

def Selects (c : (J → Prop) → Prop) (i : J) : Prop :=
  c (singleton i) ↔ c (top J)

theorem mixed_congr {p q r p' q' r' : Prop}
    (hp : p ↔ p') (hq : q ↔ q') (hr : r ↔ r')
    (h : Mixed p q r) : Mixed p' q' r' := by
  intro h'
  exact h ⟨hp.trans (h'.1.trans hq.symm), hq.trans (h'.2.trans hr.symm)⟩

private theorem opposite (em : LogicEM) {p q d : Prop}
    (hp : ¬ (p ↔ d)) (hq : ¬ (q ↔ d)) : p ↔ q := by
  cases em d with
  | inl hd =>
    exact ⟨fun a => False.elim (hp ⟨fun _ => hd, fun _ => a⟩),
           fun b => False.elim (hq ⟨fun _ => hd, fun _ => b⟩)⟩
  | inr hd =>
    have force : ∀ r : Prop, (¬ (r ↔ d)) → r := by
      intro r hr
      cases em r with
      | inl t => exact t
      | inr t => exact False.elim (hr ⟨fun a => False.elim (t a), fun b => False.elim (hd b)⟩)
    exact ⟨fun _ => force q hq, fun _ => force p hp⟩

private theorem mixed_compl (p : Prop) : Mixed p p (¬ p) := by
  intro h
  have hn : ¬ p := fun hp => h.2.mp hp hp
  exact hn (h.2.mpr hn)

private theorem mixed_split (i j : J) (s : List J) :
    Mixed (singleton i j) (support s j) (¬ support (i :: s) j) := by
  intro h
  have hn : ¬ support (i :: s) j := by
    intro hm
    have hm₁ : j = i ∨ j ∈ s := List.mem_cons.mp hm
    have ht : support s j := hm₁.elim h.1.mp (fun t => t)
    exact h.2.mp ht hm
  exact hn (List.mem_cons.mpr (Or.inr (h.2.mpr hn)))

/-- A finite support with the color of the full array yields a winning singleton. -/
theorem finite_winner (em : LogicEM) {c : (J → Prop) → Prop} (hc : Admissible c)
    (s : List J) (hs : c (support s) ↔ c (top J)) : ∃ i, Selects c i := by
  induction s with
  | nil =>
    have h := hc (support []) (support []) (top J) (by
      intro j hj
      have hm : j ∈ ([] : List J) := hj.2.mpr True.intro
      cases hm)
    exact False.elim (h ⟨Iff.rfl, hs⟩)
  | cons i s ih =>
    cases em (Selects c i) with
    | inl hi => exact ⟨i, hi⟩
    | inr hi =>
      change ¬ (c (singleton i) ↔ c (top J)) at hi
      apply ih
      cases em (c (support s) ↔ c (top J)) with
      | inl ht => exact ht
      | inr ht =>
        let z : J → Prop := fun j => ¬ support (i :: s) j
        have hz : ¬ (c z ↔ c (top J)) := by
          intro h
          exact hc (support (i :: s)) (support (i :: s)) z
            (fun j => mixed_compl (support (i :: s) j)) ⟨Iff.rfl, hs.trans h.symm⟩
        exact False.elim (hc (singleton i) (support s) z (fun j => mixed_split i j s)
          ⟨opposite em hi ht, opposite em ht hz⟩)

/-- Any vertex of the top color must contain the winning index. -/
private theorem contains_index (em : LogicEM) {c : (J → Prop) → Prop}
    (hc : Admissible c) {i : J} (hi : Selects c i) {x : J → Prop}
    (hx : c x ↔ c (top J)) : x i := by
  cases em (x i) with
  | inl h => exact h
  | inr h =>
    have ht := hc (singleton i) x (top J) (by
      intro k he
      have hk : x k := he.2.mpr True.intro
      have hki : k = i := he.1.mpr hk
      exact h (hki ▸ hk))
    exact False.elim (ht ⟨Iff.trans hi hx.symm, hx⟩)

/-- After naming the top color, the entire binary coloring reads this one index. -/
theorem readout (em : LogicEM) {c : (J → Prop) → Prop} (hc : Admissible c)
    {i : J} (hi : Selects c i) (x : J → Prop) :
    (c x ↔ c (top J)) ↔ x i := by
  refine ⟨contains_index em hc hi, ?_⟩
  intro hx
  cases em (c x ↔ c (top J)) with
  | inl h => exact h
  | inr h =>
    let z : J → Prop := fun j => ¬ x j
    have hz : ¬ (c z ↔ c x) := by
      intro hzx
      exact hc x x z (fun j => mixed_compl (x j)) ⟨Iff.rfl, hzx.symm⟩
    have ht : c z ↔ c (top J) := opposite em hz (fun htx => h htx.symm)
    have hn : ¬ x i := contains_index em hc hi (x := z) ht
    exact False.elim (hn hx)

theorem unique_winner (em : LogicEM) {c : (J → Prop) → Prop} (hc : Admissible c)
    {i j : J} (hi : Selects c i) (hj : Selects c j) : i = j := by
  exact (readout em hc hi (singleton j)).mp hj

/-- The finite list is eliminated inside a proposition. No family of lists is chosen. -/
theorem recover (em : LogicEM) {c : (J → Prop) → Prop}
    (hc : Admissible c) (hl : Local c (top J)) :
    ∃ i, Selects c i ∧ ∀ j, Selects c j → j = i := by
  obtain ⟨s, hs⟩ := hl
  have h : c (top J) ↔ c (support s) :=
    hs (support s) (fun _ hm => ⟨fun _ => hm, fun _ => True.intro⟩)
  obtain ⟨i, hi⟩ := finite_winner em hc s h.symm
  exact ⟨i, hi, fun _ hj => unique_winner em hc hj hi⟩

end Cube

def CubeFamily {L : Type u} (I : L → Type v) : Prop :=
  ∃ c : (∀ l, (I l → Prop) → Prop),
    ∀ l, Cube.Admissible (c l) ∧ ∀ x, Cube.Local (c l) x

def CubePrinciple : Prop :=
  ∀ (L : Type u) (I : L → Type v), (∀ l, Nonempty (I l)) → CubeFamily I

theorem cube_of_graph {L : Type u} {I : L → Type v} (h : HasGraph I) : CubeFamily I := by
  obtain ⟨G, hG⟩ := h
  let c : ∀ l, (I l → Prop) → Prop := fun l x => ∃ j, G l j ∧ x j
  refine ⟨c, ?_⟩
  intro l
  obtain ⟨i, hi, hu⟩ := hG l
  have readAt : ∀ x : I l → Prop, c l x ↔ x i := by
    intro x
    constructor
    · rintro ⟨j, hj, hx⟩
      exact (hu j hj) ▸ hx
    · exact fun hx => ⟨i, hi, hx⟩
  constructor
  · intro x y z hxyz
    exact Cube.mixed_congr (readAt x).symm (readAt y).symm (readAt z).symm (hxyz i)
  · intro x
    refine ⟨[i], ?_⟩
    intro y hxy
    exact (readAt x).trans ((hxy i (List.Mem.head [])).trans (readAt y).symm)

theorem graph_of_cube (em : LogicEM) {L : Type u} {I : L → Type v}
    (h : CubeFamily I) : HasGraph I := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun l => Cube.Selects (c l),
    fun l => Cube.recover em (hc l).1 ((hc l).2 (Cube.top (I l)))⟩

theorem cube_iff_graph (em : LogicEM) {L : Type u} (I : L → Type v) :
    CubeFamily I ↔ HasGraph I :=
  ⟨graph_of_cube em, cube_of_graph⟩

theorem CUBE_IFF_GRAPH_AC (em : LogicEM) : CubePrinciple.{u,v} ↔ GraphAC.{u,v} :=
  ⟨fun h L I hn => graph_of_cube em (h L I hn),
   fun h L I hn => cube_of_graph (h L I hn)⟩

end RoyalCourtChoice
