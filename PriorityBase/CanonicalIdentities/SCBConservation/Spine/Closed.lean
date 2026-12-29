import SCBConservation.Spine.Arithmetic

/-! No variable of the original formula is captured by the HF binder. -/
set_option autoImplicit false
namespace SCBConservation
namespace HF

private theorem adj_free {i j : ℕ} (h : F.free i (closedUnderAdjunction j)) : i = j := by
  by_contra hn
  by_cases h2 : i = 2
  · subst i
    simp [closedUnderAdjunction, F.conj, F.ex, F.neg, F.free, hn] at h
  by_cases h3 : i = 3
  · subst i
    simp [closedUnderAdjunction, F.conj, F.ex, F.neg, F.free, hn] at h
  by_cases h4 : i = 4
  · subst i
    simp [closedUnderAdjunction, F.conj, F.ex, F.neg, F.free, hn] at h
  by_cases h5 : i = 5
  · subst i
    simp [closedUnderAdjunction, F.conj, F.ex, F.neg, F.free, hn] at h
  simp [closedUnderAdjunction, F.conj, F.ex, F.neg, F.bi, F.disj, F.free,
    h2, h3, h4, h5, hn] at h

theorem atZero_free {i : ℕ} (h : F.free i atZero) : i = 0 := by
  unfold atZero at h
  rcases Test.free_conj h with h | h
  · exact adj_free h
  · have hi := h.1
    rcases h.2 with he | hsub
    · exact (hi (adj_free he)).elim
    · have h2 := hsub.1
      have hh := hsub.2
      simp only [F.free, hi, h2, false_or, or_false] at hh
      exact hh

theorem inside_free {i : ℕ} (p : F) (h : F.free (i+1) (inside p)) :
    F.free i p := by
  induction p with
  | bot => exact h
  | eqv a b =>
    rcases h with ha | hb
    · exact Or.inl (Nat.succ.inj ha)
    · exact Or.inr (Nat.succ.inj hb)
  | mem a b =>
    rcases h with ha | hb
    · exact Or.inl (Nat.succ.inj ha)
    · exact Or.inr (Nat.succ.inj hb)
  | imp p q ip iq =>
    rcases h with hp | hq
    · exact Or.inl (ip hp)
    · exact Or.inr (iq hq)
  | all j p ih =>
    have hn := h.1
    refine ⟨fun he => hn (congrArg Nat.succ he), ih ?_⟩
    rcases h.2 with (he | hz) | hp
    · exact (hn he).elim
    · exact (Nat.succ_ne_zero i hz).elim
    · exact hp

theorem sentence_closed {p : F} (hc : p.Closed) : (sentence p).Closed := by
  intro i hi
  have hn := hi.1
  rcases hi.2 with h | h
  · exact hn (atZero_free h)
  · cases i with
    | zero => exact hn rfl
    | succ i => exact hc i (inside_free p h)

end HF

/-- The arithmetic presentation needs no object-language identification
premise for the statement in that presentation itself. -/
def Test.representation (D : Test) : Representation D.statement where
  closed := HF.sentence_closed D.closed
  arithmetic := D.body
  noParams := D.closed
  identifies := by
    intro M _ ρ
    exact (eval_bi M ρ _ _).mpr Iff.rfl

end SCBConservation
