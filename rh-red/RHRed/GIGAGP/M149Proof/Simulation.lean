import RHRed.GIGAGP.M149Proof.Registers

/-!
The computation between comparisons is factored through Microcode.
Each successful stage takes strictly positive time. This rules out a halt
between any two stages, even if execution never reaches a bad comparison.
-/

set_option autoImplicit false
namespace GPArithmetic.M149.Machine

def ImplementsPasses : Prop := ∀ q : ℕ, 2 ≤ q → Microcode q

def stage (i p z : ℕ) : Config := prep (Program.pair i).1 (Program.pair i).2 p z

theorem advance_run (q n p z : ℕ) :
    ∃ k z', run k (nextPair q n p z) =
      prep (Program.advance q n).1 (Program.advance q n).2 p z' := by
  cases n with
  | zero => exact ⟨_, _, zero_advance q p z⟩
  | succ n => exact ⟨_, _, positive_advance q n p z⟩

theorem next_stage (m : ImplementsPasses) (i p z : ℕ)
    (h : A (Program.pair i).1 (Program.pair i).2 ≤ B (Program.pair i).1 (Program.pair i).2) :
    ∃ k p' z', run (k+1) (stage i p z) = stage (i+1) p' z' := by
  have ha := Program.pair_admissible i
  obtain ⟨t, p₁, z₁, ht⟩ := (m _ ha.1).pass_run _ p z ha
  obtain ⟨u, hu⟩ := flag_progress _ _ p₁ (pairRight (Program.pair i).1 (Program.pair i).2 z₁) h
  let p₂ := p₁ + (1 + 4 + A (Program.pair i).1 (Program.pair i).2 +
    (B (Program.pair i).1 (Program.pair i).2 + 1)) - 11
  obtain ⟨v, z₂, hv⟩ := advance_run (Program.pair i).1 (Program.pair i).2 p₂ z₁
  refine ⟨t + u + v, p₂, z₂, ?_⟩
  unfold stage
  rw [show t + u + v + 1 = t + (u+1) + v by omega, run_add _ v, run_add t, ht, hu, Program.pair]
  exact hv

theorem comparison_at_stage (m : ImplementsPasses) (i p z : ℕ)
    (h : ¬ Halts (stage i p z)) :
    A (Program.pair i).1 (Program.pair i).2 ≤ B (Program.pair i).1 (Program.pair i).2 := by
  have ha := Program.pair_admissible i
  obtain ⟨t, p', z', ht⟩ := (m _ ha.1).pass_run _ p z ha
  apply le_of_not_gt
  intro hbad
  apply h
  unfold stage
  rw [halts_run t, ht, flag_iff]
  exact Or.inl hbad

theorem comparisons_of_nonhalt (m : ImplementsPasses) (h : ¬ HaltsOnBlank) : Comparisons := by
  have reachable (i : ℕ) : ∃ p z, ¬ Halts (stage i p z) := by
    induction i with
    | zero =>
      rw [haltsOnBlank_iff_firstPair, firstPair_eq] at h
      exact ⟨0, 0, h⟩
    | succ i ih =>
      obtain ⟨p, z, hi⟩ := ih
      obtain ⟨k, p', z', hk⟩ := next_stage m i p z (comparison_at_stage m i p z hi)
      rw [halts_run (k+1), hk] at hi
      exact ⟨_, _, hi⟩
  intro q n ha
  obtain ⟨i, hi⟩ := Program.cover ha
  obtain ⟨p, z, hs⟩ := reachable i
  have hh := comparison_at_stage m i p z hs
  rw [hi] at hh
  exact hh

theorem nonhalt_of_comparisons (m : ImplementsPasses) (h : Comparisons) : ¬ HaltsOnBlank := by
  have live (t i p z : ℕ) : (run t (stage i p z)).state ≠ none := by
    induction t using Nat.strong_induction_on generalizing i p z with
    | h t ih =>
      intro ht
      obtain ⟨k, p', z', hk⟩ := next_stage m i p z (h _ _ (Program.pair_admissible i))
      have hd : (stage (i+1) p' z').state ≠ none := by exact Option.some_ne_none _
      obtain ⟨u, hlt, hu⟩ := shorter_halt hk hd ht
      exact ih u hlt _ _ _ hu
  rw [haltsOnBlank_iff_firstPair, firstPair_eq]
  rintro ⟨t, ht⟩
  exact live t 0 0 0 ht

theorem nonhalt_iff_allGIGA (m : ImplementsPasses) : (¬ HaltsOnBlank) ↔ AllGIGA :=
  Iff.trans ⟨comparisons_of_nonhalt m, nonhalt_of_comparisons m⟩ comparisons_iff_allGIGA

#print axioms nonhalt_iff_allGIGA
end GPArithmetic.M149.Machine
