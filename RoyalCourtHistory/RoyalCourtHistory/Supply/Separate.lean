import RoyalCourtHistory.Supply.Witness

/-! BX40 Step 3. Separate all ordered pairs crossing a bit at once for any given map. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Classical Cardinal

def bitTest (π : ℕ → ℕ) (i : Idx) (z : Bool) : Test :=
  fun n => makeMatrix.bit i (π n) = z

def prescribe (π : ℕ → ℕ) (a : Set Idx) (v : Idx → Bool) : Rule :=
  {q | ∃ i ∈ a, q = bitTest π i (v i)}

theorem prescribe_fits {π : ℕ → ℕ} {B : Rule} {H : Record} (hg : Good π B H)
    (x : Labels) {a : Set Idx} (ha : ∀ i ∈ a, i ∉ H.used)
    (v : Idx → Bool) {p : Pattern} (hp : Away p H.used) (hd : Away p a) :
    ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π) ∧ Holds U (prescribe π a v) := by
  have hf (s : Finset ↥a) :
      ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π) ∧
        ∀ i ∈ s, U.large (bitTest π i.val (v i.val)) := by
    let q : Pattern := ⟨s.image Subtype.val, v, fun _ => ∅⟩
    have sub (i : Idx) (hi : i ∈ q.dom) : i ∈ a := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hq : Away q H.used := fun i hi => ha i (sub i hi)
    have dis (i : Idx) (hi : i ∈ p.dom) (hj : i ∈ q.dom) := hd i hi (sub i hj)
    obtain ⟨t,ht,ht'⟩ := join_pattern hp hq dis π
    obtain ⟨U,hu,h⟩ := hg x t ht
    refine ⟨U,hu,U.mono h (fun n hn => (ht' n hn).1),?_⟩
    intro i hi
    have e : i.val ∈ q.dom := Finset.mem_image.mpr ⟨i,hi,rfl⟩
    exact U.mono h (fun n hn => (ht' n hn).2.1 i.val e)
  choose V hv using hf
  obtain ⟨P,hP⟩ := finLimit V
  refine ⟨P,⟨?_,?_⟩,hP _ ⟨∅,fun s _ => (hv s).2.1⟩,?_⟩
  · intro q hq
    exact hP q ⟨∅,fun s _ => (hv s).1.1 q hq⟩
  · intro A hA q hq
    exact hP q ⟨∅,fun s _ => (hv s).1.2 A hA q hq⟩
  · rintro _ ⟨i,hi,rfl⟩
    let j : ↥a := ⟨i,hi⟩
    exact hP _ ⟨{j},fun s hs => (hv s).2.2 j (hs (Finset.mem_singleton_self _))⟩

def Separates (T : Labels → Prop) (f : ℕ → ℕ) (W : Labels → Point) : Prop :=
  ∀ x y, ¬ T x → T y → ¬ Push (W x) f (W y)

theorem separateStep (π : ℕ → ℕ) (B : Rule) (T : Labels → Prop) (f : ℕ → ℕ)
    (κ : Cardinal.{0}) (hk : ℵ₀ ≤ κ) (hlt : κ < 𝔠) (H : Record)
    (hs : Small κ H) (hg : Good π B H) :
    ∃ J : Record, Extends H J ∧ Small κ J ∧ Good π B J ∧
      ∀ W, Fits B J W → Separates T f W := by
  let D := {i : Idx // i ∉ H.used}
  let d : D → Test := fun i n => bitTest π i.val false (f n)
  obtain ⟨W,hw,hsel⟩ := select_rejections hk hs π B d
  let S : Set Idx := Set.range (fun w : ↥W => w.val.2.val)
  have hS : #S ≤ κ := small_range _ hw
  obtain ⟨r,hr⟩ := fresh (small_join hk hs.1 hS) hlt
  have hr₀ : r ∉ H.used := fun h => hr (Or.inl h)
  have hr₁ : r ∉ S := fun h => hr (Or.inr h)
  let r' : D := ⟨r,hr₀⟩
  let a : Set Idx := {r} ∪ S
  have ha (i : Idx) (hi : i ∈ a) : i ∉ H.used := by
    rcases hi with h | ⟨w,rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact hr₀
    · exact w.val.2.property
  let v (i : Idx) : Bool := if i = r then true else false
  let targetRule := prescribe π a v
  let lost := a ∪ retired W
  have hl : #lost ≤ κ := small_join hk (small_join hk (small_one hk r) hS) (retired_small hk hw)
  let choices : Set Rule := ({targetRule} ∪ {({d r'} : Rule)}) ∪
    ((fun w : Pattern × D => ({w.1.test π} : Rule)) '' W)
  have hc : #choices ≤ κ :=
    small_join hk (small_join hk (small_one hk _) (small_one hk _)) (rejected_small hk π hw)
  have pick (x : Labels) :
      ∃ A : Rule, A ∈ choices ∧
        (∀ p : Pattern, Away p (H.used ∪ lost) →
          ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π) ∧ Holds U A) ∧
        (T x → A = targetRule) ∧
        (¬ T x → ∀ U V, Accept B (H.sel x) U → Holds U A →
          Holds V targetRule → ¬ Push U f V) := by
    by_cases tx : T x
    · refine ⟨targetRule,Or.inl (Or.inl rfl),?_,fun _ => rfl,fun hn => (hn tx).elim⟩
      intro p hp
      exact prescribe_fits hg x ha v (hp.weaken Set.subset_union_left)
        (hp.weaken (fun _ h => Or.inr (Or.inl h)))
    by_cases hu : Works π B H x d
    · refine ⟨{d r'},Or.inl (Or.inr rfl),?_,fun h => (tx h).elim,?_⟩
      · intro p hp
        obtain ⟨U,hU,hp',hd⟩ := hu p (hp.weaken Set.subset_union_left) r'
        exact ⟨U,hU,hp',holds_single.mpr hd⟩
      · intro _ U V _ hU hV hf
        have hvr : V.large (bitTest π r true) := by
          have e : v r = true := if_pos rfl
          exact hV _ ⟨r,Or.inl rfl,by rw [e]⟩
        obtain ⟨n,h₀,h₁⟩ := U.witness (U.both (holds_single.mp hU) ((hf _).mp hvr))
        have h₀' : makeMatrix.bit r (π (f n)) = false := h₀
        have h₁' : makeMatrix.bit r (π (f n)) = true := h₁
        exact Bool.false_ne_true (h₀'.symm.trans h₁')
    · obtain ⟨w,hw',hj⟩ := hsel x hu
      refine ⟨{w.1.test π},Or.inr ⟨w,hw',rfl⟩,?_,fun h => (tx h).elim,?_⟩
      · intro p hp
        exact rejection_fits hw' hj hg (hp.weaken Set.subset_union_left)
          (hp.weaken (fun _ h => Or.inr (Or.inr h)))
      · intro _ U V hA hU hV hf
        have ht : w.2.val ∈ S := ⟨⟨w,hw'⟩,rfl⟩
        have he : w.2.val ≠ r := fun e => hr₁ (e ▸ ht)
        have ev : v w.2.val = false := if_neg he
        have ht' : V.large (bitTest π w.2.val false) :=
          hV _ ⟨w.2.val,Or.inr ht,by rw [ev]⟩
        exact hj.2 U hA (holds_single.mp hU) ((hf _).mp ht')
  choose A hA using pick
  have hrange : Set.range A ⊆ choices := by
    rintro _ ⟨x,rfl⟩
    exact (hA x).1
  have he := add_ext H lost A
  refine ⟨addRule H lost A,he,add_small hk hs hl
    ((Cardinal.mk_le_mk_of_subset hrange).trans hc),good_add (fun x => (hA x).2.1),?_⟩
  intro V hV x y hx hy
  have htarget := hV.added y
  rw [(hA y).2.2.1 hy] at htarget
  exact (hA x).2.2.2 hx (V x) (V y) (hV.restrict he x) (hV.added x) htarget

end
end RoyalCourtHistory.Supply
