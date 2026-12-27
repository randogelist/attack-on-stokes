import RoyalCourtFullChoice.Spine.Definitions

/-! The red-family rule produces a first point. An order with first points gives a coloring. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

variable {X : Type u}

theorem coloring_first_witness {red : Coloring X} (h : Valid red)
    (A : Part X) (hA : ∃ t, A t) :
    ∃ i, A i ∧ (∀ j, A j → ¬ edge red j i) ∧
      (∀ j, A j → i ≠ j → edge red i j) ∧
      (∀ P N, red P N → (∀ t, P t → A t) → (∀ t, N t → A t) → ¬ N i) := by
  let F : Part X → Part X → Prop := fun P N =>
    red P N ∧ (∀ t, P t → A t) ∧ (∀ t, N t → A t)
  have hF : ∃ P N, F P N := by
    obtain ⟨x, hx⟩ := hA
    let E : Part X := fun _ => False
    have hs : ∀ t, singletonPart x t → A t := by
      intro t ht
      change t = x at ht
      exact ht.symm ▸ hx
    have he : ∀ t, E t → A t := fun _ h0 => False.elim h0
    rcases h.1 (singletonPart x) E (fun _ _ h0 => h0)
        ⟨x, Or.inl rfl⟩ with hr | hr
    · exact ⟨singletonPart x, E, hr, hs, he⟩
    · exact ⟨E, singletonPart x, hr, he, hs⟩
  obtain ⟨i, ⟨P, N, hp, hi⟩, hno⟩ := h.2 F hF (fun _ _ hpn => hpn.1)
  have ai : A i := hp.2.1 i hi
  have noneIn : ∀ j, A j → ¬ edge red j i := by
    intro j aj hji
    have hf : F (singletonPart j) (singletonPart i) := by
      refine ⟨hji, ?_, ?_⟩
      · intro t ht
        change t = j at ht
        exact ht.symm ▸ aj
      · intro t ht
        change t = i at ht
        exact ht.symm ▸ ai
    exact hno (singletonPart j) (singletonPart i) hf rfl
  refine ⟨i, ai, noneIn, ?_, fun B D hbd ba da => hno B D ⟨hbd, ba, da⟩⟩
  intro j aj hij
  have hsep : Separated (singletonPart i) (singletonPart j) := by
    intro t hti htj
    change t = i at hti
    change t = j at htj
    exact hij (hti.symm.trans htj)
  rcases h.1 (singletonPart i) (singletonPart j) hsep
      ⟨i, Or.inl rfl⟩ with hfor | hback
  · exact hfor
  · exact False.elim (noneIn j aj hback)

theorem coloring_first {red : Coloring X} (h : Valid red) :
    FirstOnAll (edge red) := by
  intro A hA
  obtain ⟨i, hi, hIn, hOut, _⟩ := coloring_first_witness h A hA
  exact ⟨i, hi, hIn, hOut⟩

theorem first_coloring {r : X → X → Prop} (h : FirstOnAll r) :
    Valid (earlierPositive r) := by
  constructor
  · intro P N hsep hne
    obtain ⟨x, hx, _, hxout⟩ := h (fun t => P t ∨ N t) hne
    rcases hx with hp | hn
    · left
      refine ⟨x, hp, ?_⟩
      intro y hy
      exact hxout y (Or.inr hy) (fun hxy => hsep y (hxy ▸ hp) hy)
    · right
      refine ⟨x, hn, ?_⟩
      intro y hy
      exact hxout y (Or.inl hy) (fun hxy => hsep y hy (hxy ▸ hn))
  · intro F hne hred
    let A : Part X := fun x => ∃ P N, F P N ∧ P x
    have ha : ∃ x, A x := by
      obtain ⟨P, N, hpn⟩ := hne
      obtain ⟨x, hp, _⟩ := hred P N hpn
      exact ⟨x, P, N, hpn, hp⟩
    obtain ⟨i, hi, hno, _⟩ := h A ha
    refine ⟨i, hi, ?_⟩
    intro P N hpn hn
    obtain ⟨x, hp, hlt⟩ := hred P N hpn
    exact hno x ⟨P, N, hpn, hp⟩ (hlt i hn)

theorem first_selector (em : ∀ p : Prop, p ∨ ¬ p)
    {r : X → X → Prop} (h : FirstOnAll r) :
    Selects (minimalGraph r) := by
  refine ⟨fun _ _ hax => hax.1, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, hx, hn, _⟩ := h A hA
    exact ⟨x, hx, hn⟩
  · intro A x y hx hy
    obtain ⟨z, hz, _, hout⟩ := h A ⟨x, hx.1⟩
    have uniq : ∀ t, minimalGraph r A t → z = t := by
      intro t ht
      rcases em (z = t) with e | ne
      · exact e
      · exact False.elim (ht.2 z hz (hout t ht.1 ne))
    exact (uniq x hx).symm.trans (uniq y hy)

end RoyalCourt.FullChoice
