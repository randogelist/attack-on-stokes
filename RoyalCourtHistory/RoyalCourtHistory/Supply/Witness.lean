import RoyalCourtHistory.Supply.Reserve

/-! A small list of obstructions covers every label at a stage, even when the continuum is singular. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Classical Cardinal

variable {π : ℕ → ℕ} {B : Rule} {H : Record} {D : Type} {κ : Cardinal.{0}}

def Works (π : ℕ → ℕ) (B : Rule) (H : Record) (x : Labels) (d : D → Test) : Prop :=
  ∀ p : Pattern, Away p H.used → ∀ i : D, ∃ U, Accept B (H.sel x) U ∧
    U.large (p.test π) ∧ U.large (d i)

def Reject (π : ℕ → ℕ) (B : Rule) (H : Record) (x : Labels) (d : D → Test)
    (w : Pattern × D) : Prop :=
  Away w.1 H.used ∧ ∀ U, Accept B (H.sel x) U → U.large (w.1.test π) → ¬ U.large (d w.2)

/-- The finite support counts families of constraints, not individual tests. -/
def Obstruct (π : ℕ → ℕ) (B : Rule) (H : Record) (d : D → Test)
    (E : Finset ↥H.pool) (w : Pattern × D) : Prop :=
  Away w.1 H.used ∧ ∀ U, Holds U B → (∀ a ∈ E, Holds U a.val) →
    U.large (w.1.test π) → ¬ U.large (d w.2)

theorem finite_obstruction {x : Labels} {d : D → Test} (h : ¬ Works π B H x d) :
    ∃ E : Finset ↥H.pool, (∀ a ∈ E, a.val ∈ H.sel x) ∧ ∃ w, Obstruct π B H d E w := by
  by_contra hn
  apply h
  intro p hp i
  have hf (s : Finset ↥H.pool) :
      ∃ U, Holds U B ∧ (∀ a ∈ s, a.val ∈ H.sel x → Holds U a.val) ∧
        U.large (p.test π) ∧ U.large (d i) := by
    by_contra hu
    let E := s.filter (fun a => a.val ∈ H.sel x)
    refine hn ⟨E, fun _ ha => (Finset.mem_filter.mp ha).2, (p,i), hp, ?_⟩
    intro U hb he h₁ h₂
    exact hu ⟨U,hb,fun a ha hax => he a (Finset.mem_filter.mpr ⟨ha,hax⟩),h₁,h₂⟩
  choose V hv using hf
  obtain ⟨P,hP⟩ := finLimit V
  refine ⟨P,⟨?_,?_⟩,hP _ ⟨∅,fun s _ => (hv s).2.2.1⟩,
    hP _ ⟨∅,fun s _ => (hv s).2.2.2⟩⟩
  · intro q hq
    exact hP q ⟨∅,fun s _ => (hv s).1 q hq⟩
  · intro A ha q hq
    let a : ↥H.pool := ⟨A,x,ha⟩
    exact hP q ⟨{a},fun s hs => (hv s).2.1 a (hs (Finset.mem_singleton_self _)) ha q hq⟩

theorem select_rejections (hk : ℵ₀ ≤ κ) (hs : Small κ H) (π : ℕ → ℕ) (B : Rule)
    (d : D → Test) :
    ∃ W : Set (Pattern × D), #W ≤ κ ∧ ∀ x, ¬ Works π B H x d →
      ∃ w ∈ W, Reject π B H x d w := by
  let casesSet : Set (Finset ↥H.pool) := {e | ∃ w, Obstruct π B H d e w}
  have hw (e : ↥casesSet) : ∃ w, Obstruct π B H d e.val w := e.property
  choose f hf using hw
  refine ⟨Set.range f,small_range f ((Cardinal.mk_set_le casesSet).trans
    (small_finsets hk hs.2)),?_⟩
  intro x hx
  obtain ⟨E,hE,he⟩ := finite_obstruction hx
  let e : ↥casesSet := ⟨E,he⟩
  refine ⟨f e,⟨e,rfl⟩,(hf e).1,?_⟩
  intro U hu
  exact (hf e).2 U hu.1 (fun a ha => hu.2 a.val (hE a ha))

def retired (W : Set (Pattern × D)) : Set Idx :=
  ⋃ w : ↥W, (↑w.val.1.dom : Set Idx)

theorem retired_small (hk : ℵ₀ ≤ κ) {W : Set (Pattern × D)} (hw : #W ≤ κ) :
    #(retired W) ≤ κ :=
  small_family hk hw _ (fun w => (Cardinal.finset_card_lt_aleph0 w.val.1.dom).le.trans hk)

theorem rejection_fits {x : Labels} {d : D → Test} {W : Set (Pattern × D)}
    {w : Pattern × D} (hw : w ∈ W) (hr : Reject π B H x d w)
    (hg : Good π B H) {p : Pattern} (hp : Away p H.used) (ha : Away p (retired W)) :
    ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π) ∧ Holds U {w.1.test π} := by
  have dis (r : Idx) (h : r ∈ p.dom) (h' : r ∈ w.1.dom) : False :=
    ha r h (Set.mem_iUnion.mpr ⟨⟨w,hw⟩,h'⟩)
  obtain ⟨t,ht,ht'⟩ := join_pattern hp hr.1 dis π
  obtain ⟨U,hu,hu'⟩ := hg x t ht
  exact ⟨U,hu,U.mono hu' (fun n hn => (ht' n hn).1),
    holds_single.mpr (U.mono hu' (fun n hn => (ht' n hn).2))⟩

theorem rejected_small (hk : ℵ₀ ≤ κ) (π : ℕ → ℕ) {W : Set (Pattern × D)}
    (hw : #W ≤ κ) : #((fun w : Pattern × D => ({w.1.test π} : Rule)) '' W) ≤ κ :=
  Cardinal.mk_image_le.trans hw

theorem Away.weaken {p : Pattern} {a b : Set Idx} (hp : Away p b) (h : a ⊆ b) :
    Away p a := fun i hi e => hp i hi (h e)

end
end RoyalCourtHistory.Supply
