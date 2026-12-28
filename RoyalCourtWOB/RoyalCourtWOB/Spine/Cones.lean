import RoyalCourtWOB.Spine.Basic

/-!
Interface to the forcing argument. A vote is the decision of ONE fixed
formula at a tail condition. Its truth and the projected first-stage
decisions are distinct inputs. No coloring obstruction is an input.
-/

namespace RoyalCourtWOB

set_option autoImplicit false

def pairVertex (x y : Vertex) : Vertex :=
  fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

theorem pairVertex_inj {x y x' y' : Vertex}
    (h : pairVertex x y = pairVertex x' y') : x = x' ∧ y = y' := by
  constructor
  · funext n
    have hh := congrFun h (2*n)
    have h₀ : (2*n) % 2 = 0 := by omega
    have h₁ : (2*n) / 2 = n := by omega
    simpa only [pairVertex, h₀, if_true, h₁] using hh
  · funext n
    have hh := congrFun h (2*n+1)
    have h₀ : (2*n+1) % 2 ≠ 0 := by omega
    have h₁ : (2*n+1) / 2 = n := by omega
    simpa only [pairVertex, if_neg h₀, h₁] using hh

/-- A stage records a real coding the past. Old perfect bodies and cone
maps are interpreted on current reals. Only the domain of a map matters.
Generic means a branch giving the designated intermediate extension. -/
structure Stage where
  code : Vertex
  tree : Set Vertex → Prop
  generic : Vertex → Prop
  cone : Set Vertex → Set Vertex → (Vertex → Vertex) → Prop

def Stage.point (S : Stage) (y : Vertex) : Vertex := pairVertex S.code y

structure Transport (S : Stage) : Prop where
  seed : ∃ y, S.generic y
  intoTree : ∀ T, S.tree T → ∃ f, S.cone Set.univ T f
  maps : ∀ P Q f, S.cone P Q f → ∀ y ∈ P, f y ∈ Q
  preserves : ∀ P Q f, S.cone P Q f → ∀ y ∈ P, S.generic y → S.generic (f y)

/-- One orientation of a matching is recorded. -/
def MatchBelow (S : Stage) (G : Graph) : Prop :=
  ∀ T, S.tree T →
    ∃ (P Q : Set Vertex) (f : Vertex → Vertex),
      S.tree P ∧ S.tree Q ∧ P ⊆ T ∧ Q ⊆ T ∧ Disjoint P Q ∧
      S.cone P Q f ∧ ∀ y ∈ P, G (S.point y, S.point (f y))

theorem generic_in_tree {S : Stage} (tr : Transport S)
    {T : Set Vertex} (ht : S.tree T) : ∃ y ∈ T, S.generic y := by
  obtain ⟨y, hy⟩ := tr.seed
  obtain ⟨f, hf⟩ := tr.intoTree T ht
  exact ⟨f y, tr.maps _ _ _ hf _ (Set.mem_univ y),
    tr.preserves _ _ _ hf _ (Set.mem_univ y) hy⟩

theorem matched_generics {S : Stage} {G : Graph}
    (tr : Transport S) (hm : MatchBelow S G) {T : Set Vertex} (ht : S.tree T) :
    ∃ y z, y ∈ T ∧ z ∈ T ∧ S.generic y ∧ S.generic z ∧ y ≠ z ∧
      G (S.point y, S.point z) := by
  obtain ⟨P, Q, f, hp, _, hpt, hqt, hd, hf, he⟩ := hm T ht
  obtain ⟨y, hy, hg⟩ := generic_in_tree tr hp
  have hz : f y ∈ Q := tr.maps _ _ _ hf y hy
  refine ⟨y, f y, hpt hy, hqt hz, hg, tr.preserves _ _ _ hf y hy hg, ?_, he y hy⟩
  intro h
  exact Set.disjoint_left.mp hd hy (Eq.mpr (congrArg (fun z => z ∈ Q) h) hz)

/-- Tail laws for one bit of one formula with fixed earlier parameters.
The common refinement may be of a moved first condition and the second. -/
structure TailLaw (Q : Type) where
  stronger : Q → Q → Prop
  symmetry : (Q → Q) → Prop
  vote : Q → Bool → Prop
  move : ∀ p q, ∃ (f : Q → Q) (r : Q),
    symmetry f ∧ stronger r (f p) ∧ stronger r q
  invariant : ∀ f, symmetry f → ∀ p b, vote p b → vote (f p) b
  monotone : ∀ r p, stronger r p → ∀ b, vote p b → vote r b
  consistent : ∀ p b d, vote p b → vote p d → b = d

theorem TailLaw.unique {Q : Type} (L : TailLaw Q) {p q : Q} {b d : Bool}
    (hp : L.vote p b) (hq : L.vote q d) : b = d := by
  obtain ⟨f, r, hf, hrp, hrq⟩ := L.move p q
  exact L.consistent r b d
    (L.monotone r (f p) hrp b (L.invariant f hf p b hp))
    (L.monotone r q hrq d hq)

/-- Separate the truth lemma at the actual tail from existence of a
two-step decision. The latter only needs SOME tail below each branch. -/
structure TailReading (S : Stage) (c : Vertex → Prop) where
  Condition : Vertex → Type
  law : ∀ y, TailLaw (Condition y)
  truth : ∀ y, S.generic y → ∃ q b, (law y).vote q b ∧ (c (S.point y) ↔ b = true)
  decision : ∃ T b, S.tree T ∧
    ∀ y ∈ T, S.generic y → ∃ p, (law y).vote p b

theorem TailReading.project {S : Stage} {c : Vertex → Prop} (R : TailReading S c) :
    ∃ T b, S.tree T ∧
      ∀ y ∈ T, S.generic y → (c (S.point y) ↔ b = true) := by
  obtain ⟨T, b, ht, hd⟩ := R.decision
  refine ⟨T, b, ht, ?_⟩
  intro y hy hg
  obtain ⟨p, hp⟩ := hd y hy hg
  obtain ⟨q, d, hq, htruth⟩ := R.truth y hg
  have heq : b = d := (R.law y).unique hp hq
  rw [heq]
  exact htruth

theorem monochromatic_edge {S : Stage} {G : Graph} {c : Vertex → Prop}
    (tr : Transport S) (hm : MatchBelow S G) (R : TailReading S c) :
    ∃ e, G e ∧ (c e.1 ↔ c e.2) := by
  obtain ⟨T, b, ht, hb⟩ := R.project
  obtain ⟨y, z, hy, hz, hgy, hgz, _, he⟩ := matched_generics tr hm ht
  exact ⟨(S.point y, S.point z), he, (hb y hy hgy).trans (hb z hz hgz).symm⟩

def Captured (M : House) (stages : Stage → Prop) : Prop :=
  ∀ c, M.color c → ∃ S, stages S ∧ Nonempty (TailReading S c)

theorem no_internal_coloring {M : House} {stages : Stage → Prop} {G : Graph}
    (cap : Captured M stages) (tr : ∀ S, stages S → Transport S)
    (matching : ∀ S, stages S → MatchBelow S G) :
    ¬ ∃ c, M.color c ∧ ProperColor G c := by
  rintro ⟨c, hc, hgood⟩
  obtain ⟨S, hS, ⟨R⟩⟩ := cap c hc
  obtain ⟨e, he, same⟩ := monochromatic_edge (tr S hS) (matching S hS) R
  exact hgood e he same

end RoyalCourtWOB
