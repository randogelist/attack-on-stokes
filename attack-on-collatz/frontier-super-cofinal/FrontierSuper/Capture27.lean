import FrontierSuper.FirstReturn27

/-!
# Bad-orbit capture at `20 mod 27`

This module separates the published strongly-sufficient input into its two
natural cases: unbounded orbits and nontrivial cycles.  The elementary fact
that every natural-number orbit is either unbounded or repeats is proved here.
-/

set_option autoImplicit false
noncomputable section

namespace FrontierSuper

/-- The shortcut orbit of `n` is unbounded in `ℕ`. -/
def OrbitUnbounded (n : ℕ) : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < iter shortcut k n

/-- Two distinct times in the shortcut orbit of `n` have the same value. -/
def OrbitRepeats (n : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ iter shortcut i n = iter shortcut j n

/-- Every iterate of a positive shortcut input remains positive. -/
theorem shortcut_iter_pos {n : ℕ} (hn : 0 < n) :
    ∀ k : ℕ, 0 < iter shortcut k n := by
  intro k
  induction k generalizing n with
  | zero => simpa [iter] using hn
  | succ k ih =>
      simp only [iter]
      exact ih (n := shortcut n) (shortcut_pos hn)

/-- Any natural-number orbit is either unbounded or eventually repeats. -/
theorem orbit_unbounded_or_repeats (n : ℕ) :
    OrbitUnbounded n ∨ OrbitRepeats n := by
  classical
  by_cases h : OrbitUnbounded n
  · exact Or.inl h
  · right
    unfold OrbitUnbounded at h
    push_neg at h
    obtain ⟨B, hB⟩ := h
    let f : Fin (B + 2) → Fin (B + 1) := fun i =>
      ⟨iter shortcut i.1 n, by
        have hi := hB i.1
        omega⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hcard : B + 2 ≤ B + 1 := by
        simpa using Fintype.card_le_of_injective f hinj
      omega
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnotinj
    have hvalne : i.1 ≠ j.1 := by
      intro hval
      apply hne
      exact Fin.ext hval
    have hiter :
        iter shortcut i.1 n = iter shortcut j.1 n :=
      congrArg (fun z : Fin (B + 1) => z.1) hij
    by_cases hlt : i.1 < j.1
    · exact ⟨i.1, j.1, hlt, hiter⟩
    · have hrev : j.1 < i.1 := by omega
      exact ⟨j.1, i.1, hrev, hiter.symm⟩

/-- Published forward-sufficiency input for divergent shortcut orbits. -/
def DivergentOrbitHitsTwentyModTwentySeven : Prop :=
  ∀ n : ℕ, 0 < n → OrbitUnbounded n →
    ∃ k : ℕ, TwentyModTwentySeven (iter shortcut k n)

/-- Published cycle-sufficiency input, stated at a point on a bad periodic
orbit.  Badness excludes the terminal cycle. -/
def NontrivialCycleHitsTwentyModTwentySeven : Prop :=
  ∀ x p : ℕ, 0 < x → 0 < p → Bad x →
    iter shortcut p x = x →
    ∃ k : ℕ, TwentyModTwentySeven (iter shortcut k x)

/-- The two strongly-sufficient inputs imply capture of every hypothetical bad
orbit by `20 mod 27`. -/
theorem badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven) :
    BadOrbitHitsTwentyModTwentySeven := by
  intro n hn hbad
  rcases orbit_unbounded_or_repeats n with hunbounded | hrepeats
  · exact hdiv n hn hunbounded
  · obtain ⟨i, j, hij, heq⟩ := hrepeats
    let x := iter shortcut i n
    let p := j - i
    have hx : 0 < x := by
      dsimp [x]
      exact shortcut_iter_pos hn i
    have hp : 0 < p := by
      dsimp [p]
      omega
    have hxbad : Bad x := by
      dsimp [x]
      exact bad_iter hbad i
    have hperiod : iter shortcut p x = x := by
      dsimp [p, x]
      calc
        iter shortcut (j - i) (iter shortcut i n) =
            iter shortcut (i + (j - i)) n :=
          (iter_add shortcut i (j - i) n).symm
        _ = iter shortcut j n := by
          rw [Nat.add_sub_of_le (Nat.le_of_lt hij)]
        _ = iter shortcut i n := heq.symm
    obtain ⟨k, hk⟩ := hcycle x p hx hp hxbad hperiod
    refine ⟨i + k, ?_⟩
    rw [iter_add]
    simpa [x] using hk

end FrontierSuper
