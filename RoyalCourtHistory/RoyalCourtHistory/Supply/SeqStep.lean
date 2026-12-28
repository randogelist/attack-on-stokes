import RoyalCourtHistory.Supply.Witness
import RoyalCourtHistory.Supply.Relative

/-! BX40, Step 4. A single new rule can require continuum many columns.
A finite collection of columns is witnessed at one common level. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Classical Cardinal

private theorem finite_columns {π : ℕ → ℕ} {B : Rule} {H : Record} {x : Labels}
    {d : ℕ → Test} {r : Idx} {p : Pattern}
    (hx : Works π B H x d) (hr : r ∉ H.used) (hp : Away p H.used)
    (ha : r ∉ p.dom) (s : Finset Idx) :
    ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π) ∧
      ∀ b ∈ s, U.large (column π d r b) := by
  let q : Pattern := ⟨{r},fun _ => false,fun _ => s⟩
  have hq : Away q H.used := by
    intro i hi
    have e : i = r := Finset.mem_singleton.mp hi
    exact e.symm ▸ hr
  have hd (i : Idx) (hi : i ∈ p.dom) : i ∉ q.dom := by
    intro he
    have e : i = r := Finset.mem_singleton.mp he
    exact ha (e ▸ hi)
  obtain ⟨t,ht,ht'⟩ := join_pattern hp hq hd π
  obtain ⟨U,hu,hpat,hseq⟩ := hx t ht s.card
  refine ⟨U,hu,U.mono hpat (fun n hn => (ht' n hn).1),?_⟩
  intro b hb
  refine U.mono (U.both hseq hpat) ?_
  intro n hn
  have hlink : makeMatrix.link r b s.card (π n) :=
    (ht' n hn.2).2.2 r (Finset.mem_singleton_self r) b hb
  exact ⟨s.card,hn.1,makeMatrix.mono r b s.card (s.card+1) (π n) (Nat.le_succ _) hlink⟩

private theorem all_columns {π : ℕ → ℕ} {B : Rule} {H : Record} {x : Labels}
    {d : ℕ → Test} {r : Idx} {p : Pattern}
    (hx : Works π B H x d) (hr : r ∉ H.used) (hp : Away p H.used)
    (ha : r ∉ p.dom) :
    ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π) ∧ Holds U (Set.range (column π d r)) := by
  choose V hv using finite_columns hx hr hp ha
  obtain ⟨U,hU⟩ := finLimit V
  refine ⟨U,⟨?_,?_⟩,hU _ ⟨∅,fun s _ => (hv s).2.1⟩,?_⟩
  · intro q hq
    exact hU q ⟨∅,fun s _ => (hv s).1.1 q hq⟩
  · intro a ha' q hq
    exact hU q ⟨∅,fun s _ => (hv s).1.2 a ha' q hq⟩
  · rintro _ ⟨b,rfl⟩
    exact hU _ ⟨{b},fun s hs => (hv s).2.2 b (hs (Finset.mem_singleton_self b))⟩

/-- Schedule a sequence at all labels simultaneously. No monotonicity of d
is needed here. It enters when the resulting columns are used to separate
a countable family of other points. -/
theorem seqStep (π : ℕ → ℕ) (B : Rule) (d : ℕ → Test) (κ : Cardinal.{0})
    (hk : Cardinal.aleph0 ≤ κ) (hlt : κ < Cardinal.continuum) (H : Record)
    (hs : Small κ H) (hg : Good π B H) :
    ∃ J : Record, Extends H J ∧ Small κ J ∧ Good π B J ∧
      ∀ W, Fits B J W → ∀ x, OKSeq π d (W x) := by
  obtain ⟨R,hR,cover⟩ := select_rejections hk hs π B d
  have hret := retired_small hk hR
  obtain ⟨r,hr⟩ := fresh (small_join hk hs.1 hret) hlt
  have hr' : r ∉ H.used := fun h => hr (Or.inl h)
  let u : Set Idx := retired R ∪ {r}
  let C : Rule := Set.range (column π d r)
  let choices : Set Rule := ((fun w : Pattern × ℕ => ({w.1.test π} : Rule)) '' R) ∪ {C}
  have hu : #u ≤ κ := small_join hk hret (small_one hk r)
  have hc : #choices ≤ κ := small_join hk (rejected_small hk π hR) (small_one hk C)
  have pick (x : Labels) :
      ∃ a : Rule, a ∈ choices ∧
        (∀ p : Pattern, Away p (H.used ∪ u) →
          ∃ U, Accept B (H.sel x) U ∧ U.large (p.test π) ∧ Holds U a) ∧
        ∀ U, Accept B (H.sel x) U → Holds U a → OKSeq π d U := by
    by_cases hx : Works π B H x d
    · refine ⟨C,Or.inr rfl,?_,?_⟩
      · intro p hp
        have ha : r ∉ p.dom := fun h => hp r h (Or.inr (Or.inr rfl))
        exact all_columns hx hr' (hp.weaken Set.subset_union_left) ha
      · intro U _ hU _ _
        exact ⟨r,fun b => hU _ ⟨b,rfl⟩⟩
    · obtain ⟨w,hw,hrej⟩ := cover x hx
      refine ⟨{w.1.test π},Or.inl ⟨w,hw,rfl⟩,?_,?_⟩
      · intro p hp
        have ha : Away p (retired R) := hp.weaken (fun _ h => Or.inr (Or.inl h))
        exact rejection_fits hw hrej hg (hp.weaken Set.subset_union_left) ha
      · intro U hU hA _ hall
        exact (hrej.2 U hU (holds_single.mp hA) (hall w.2)).elim
  choose A hA using pick
  have hrange : Set.range A ⊆ choices := by
    rintro _ ⟨x,rfl⟩
    exact (hA x).1
  have ha : #(Set.range A) ≤ κ := (Cardinal.mk_le_mk_of_subset hrange).trans hc
  have he := add_ext H u A
  refine ⟨addRule H u A,he,add_small hk hs hu ha,?_,?_⟩
  · exact good_add (fun x => (hA x).2.1)
  · intro W hW x
    exact (hA x).2.2 (W x) (hW.restrict he x) (hW.added x)

end
end RoyalCourtHistory.Supply
