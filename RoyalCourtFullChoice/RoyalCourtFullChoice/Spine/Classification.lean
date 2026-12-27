import RoyalCourtFullChoice.Spine.Coloring

/-! Classification on disjoint supports. A legal word has exactly one red orientation. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

variable {X : Type u}

theorem no_swap {red : Coloring X} (h : Valid red)
    {P N : Part X} (a : red P N) (b : red N P) : False := by
  let F : Part X → Part X → Prop := fun B D => red B D ∧ red D B
  obtain ⟨i, ⟨B, D, f, p⟩, hn⟩ :=
    h.2 F ⟨P, N, a, b⟩ (fun _ _ t => t.1)
  exact hn D B ⟨f.2, f.1⟩ p

theorem red_earlier {red : Coloring X} (h : Valid red)
    {P N : Part X} (a : red P N) :
    earlierPositive (edge red) P N := by
  let F : Part X → Part X → Prop := fun B D => red B D ∧ (∀ t, B t → P t)
  obtain ⟨x, ⟨B, D, hb, bx⟩, _⟩ :=
    h.2 F ⟨P, N, a, fun _ ht => ht⟩ (fun _ _ t => t.1)
  have px : P x := hb.2 x bx
  obtain ⟨i, hi, _, hout, avoid⟩ :=
    coloring_first_witness h (fun t => P t ∨ N t) ⟨x, Or.inl px⟩
  have ni : ¬ N i := avoid P N a (fun _ ht => Or.inl ht) (fun _ ht => Or.inr ht)
  have pi : P i := by
    rcases hi with hpi | hni
    · exact hpi
    · exact False.elim (ni hni)
  refine ⟨i, pi, ?_⟩
  intro j nj
  exact hout j (Or.inr nj) (fun e => ni (e.symm ▸ nj))

theorem red_iff_earlier {red : Coloring X} (h : Valid red)
    (P N : Part X) (hs : Separated P N) :
    red P N ↔ earlierPositive (edge red) P N := by
  constructor
  · exact fun a => red_earlier h a
  · intro hp
    obtain ⟨i, hi, hlt⟩ := hp
    rcases h.1 P N hs ⟨i, Or.inl hi⟩ with a | b
    · exact a
    · exact False.elim (no_swap (first_coloring (coloring_first h)) (P := P) (N := N)
        ⟨i, hi, hlt⟩ (red_earlier h b))

theorem normalize_red {red : Coloring X} (h : Valid red) :
    ExactColoring (fun P N => Separated P N ∧ red P N) := by
  constructor
  · constructor
    · intro P N hs hn
      rcases h.1 P N hs hn with a | b
      · exact Or.inl ⟨hs, a⟩
      · exact Or.inr ⟨fun x nx px => hs x px nx, b⟩
    · intro F hn hf
      exact h.2 F hn (fun P N hp => (hf P N hp).2)
  · intro P N hp
    obtain ⟨x, hx, _⟩ := red_earlier h hp.2
    exact ⟨hp.1, x, Or.inl hx⟩

theorem exact_red_iff {red : Coloring X} (h : ExactColoring red)
    (P N : Part X) :
    red P N ↔ Separated P N ∧ earlierPositive (edge red) P N := by
  constructor
  · intro a
    exact ⟨(h.2 P N a).1, red_earlier h.1 a⟩
  · intro a
    exact (red_iff_earlier h.1 P N a.1).mpr a.2

theorem court_iff_signed : CourtColoring.{u} ↔ SignedCourtColoring.{u} := by
  constructor
  · intro h X
    obtain ⟨red, hr⟩ := h X
    exact ⟨fun P N => Separated P N ∧ red P N, normalize_red hr⟩
  · intro h X
    obtain ⟨red, hr⟩ := h X
    exact ⟨red, hr.1⟩

end RoyalCourt.FullChoice
