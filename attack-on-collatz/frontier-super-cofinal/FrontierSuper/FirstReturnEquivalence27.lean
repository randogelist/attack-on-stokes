import FrontierSuper.ReturnMeasure27

/-!
# Collatz and first-return well-foundedness

A first-return termination theorem is not merely sufficient.  Under shortcut
Collatz, the least time to reach `1` strictly decreases at every positive first
return to `20 mod 27`.  Thus the first-return relation is well-founded.

Together with any bad-orbit capture theorem, shortcut Collatz is equivalent to
well-foundedness of the first-return relation.
-/

set_option autoImplicit false
noncomputable section

namespace FrontierSuper

/-- The shortcut orbit starting at `1` or `2` stays in the terminal pair. -/
theorem iter_shortcut_terminal_pair (k : ℕ) :
    (iter shortcut k 1 = 1 ∨ iter shortcut k 1 = 2) ∧
    (iter shortcut k 2 = 1 ∨ iter shortcut k 2 = 2) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
      constructor
      · simpa [iter, shortcut] using ih.2
      · simpa [iter, shortcut] using ih.1

/-- Least shortcut time to `1`, with zero assigned to the irrelevant input
`0`. -/
noncomputable def stoppingTime27 (h : ShortcutCollatz) (n : ℕ) : ℕ :=
  if hn : 0 < n then Nat.find (h n hn) else 0

theorem stoppingTime27_spec (h : ShortcutCollatz) {n : ℕ}
    (hn : 0 < n) :
    iter shortcut (stoppingTime27 h n) n = 1 := by
  unfold stoppingTime27
  rw [dif_pos hn]
  exact Nat.find_spec (h n hn)

theorem stoppingTime27_min (h : ShortcutCollatz) {n k : ℕ}
    (hn : 0 < n) (hk : iter shortcut k n = 1) :
    stoppingTime27 h n ≤ k := by
  unfold stoppingTime27
  rw [dif_pos hn]
  exact Nat.find_min' (h n hn) ⟨k, hk⟩

/-- The least stopping time strictly decreases at every first return. -/
theorem stoppingTime27_returnRanking (h : ShortcutCollatz) :
    ReturnRanking27 (stoppingTime27 h) := by
  intro m n hret
  obtain ⟨hnsec, hmsec, steps, hsteps, hhit, _hfirst⟩ := hret
  have hn : 0 < n := twentyModTwentySeven_pos hnsec
  have hm : 0 < m := twentyModTwentySeven_pos hmsec
  let tn := stoppingTime27 h n
  let tm := stoppingTime27 h m
  have htn : iter shortcut tn n = 1 := by
    simpa [tn] using stoppingTime27_spec h hn
  have htm : iter shortcut tm m = 1 := by
    simpa [tm] using stoppingTime27_spec h hm
  have hsteps_le : steps ≤ tn := by
    by_contra hnot
    have hlt : tn < steps := by omega
    have hsplit : tn + (steps - tn) = steps :=
      Nat.add_sub_of_le (Nat.le_of_lt hlt)
    have hmterminal : m = 1 ∨ m = 2 := by
      rw [← hhit, ← hsplit, iter_add, htn]
      exact (iter_shortcut_terminal_pair (steps - tn)).1
    unfold TwentyModTwentySeven at hmsec
    rcases hmterminal with rfl | rfl <;> norm_num at hmsec
  have htail : iter shortcut (tn - steps) m = 1 := by
    calc
      iter shortcut (tn - steps) m =
          iter shortcut (tn - steps) (iter shortcut steps n) := by
        rw [hhit]
      _ = iter shortcut (steps + (tn - steps)) n :=
        (iter_add shortcut steps (tn - steps) n).symm
      _ = iter shortcut tn n := by
        rw [Nat.add_sub_of_le hsteps_le]
      _ = 1 := htn
  have htm_le : tm ≤ tn - steps := by
    simpa [tm] using stoppingTime27_min h hm htail
  have hgap : tn - steps < tn := by omega
  simpa [tm, tn] using htm_le.trans_lt hgap

/-- Shortcut Collatz implies abstract first-return well-foundedness. -/
theorem firstReturnWellFounded27_of_shortcutCollatz
    (h : ShortcutCollatz) : WellFounded FirstReturn27 :=
  wellFoundedFirstReturn27_of_natRanking
    (stoppingTime27 h) (stoppingTime27_returnRanking h)

/-- With bad-orbit capture supplied, shortcut Collatz is exactly first-return
well-foundedness. -/
theorem shortcutCollatz_iff_firstReturnWellFounded27
    (hCapture : BadOrbitHitsTwentyModTwentySeven) :
    ShortcutCollatz ↔ WellFounded FirstReturn27 := by
  constructor
  · exact firstReturnWellFounded27_of_shortcutCollatz
  · intro hWF
    exact BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture hWF

end FrontierSuper
