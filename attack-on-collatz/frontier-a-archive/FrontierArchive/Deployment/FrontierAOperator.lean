import FrontierArchive.Imports
import FrontierArchive.Deployment.CrownWitness

/-
The original clocked first-passage restart and its harmonic cemetery mass.
Failure means that no first-passage time exists at all. No finite timeout,
search budget, or uniform counting measure is used in this definition.
-/

namespace CollatzFiniteWitness.FrontierA

open scoped BigOperators

abbrev ClockedState := Option (Nat × Nat)

/-- The cemetery state is `none`; a live state stores value and elapsed time. -/
noncomputable def qStep : ClockedState → ClockedState
  | none => none
  | some (n, s) =>
      @dite ClockedState (∃ t : Nat, iterate C t n ≤ Nat.sqrt n)
        (Classical.propDecidable _)
        (fun h => some (iterate C (Nat.find h) n, s + Nat.find h))
        (fun _ => none)

noncomputable def qIter : Nat → ClockedState → ClockedState
  | 0, state => state
  | k + 1, state => qIter k (qStep state)

theorem qStep_none : qStep none = none := rfl

theorem qStep_of_entry (n s : Nat)
    (h : ∃ t : Nat, iterate C t n ≤ Nat.sqrt n) :
    qStep (some (n, s)) =
      some (iterate C (Nat.find h) n, s + Nat.find h) := by
  classical
  simp only [qStep, dif_pos h]

theorem qStep_of_no_entry (n s : Nat)
    (h : ¬∃ t : Nat, iterate C t n ≤ Nat.sqrt n) :
    qStep (some (n, s)) = none := by
  classical
  simp only [qStep, dif_neg h]

/-- Cemetery entry is exactly genuine non-entry, with no time cutoff. -/
theorem qStep_none_iff (n s : Nat) :
    qStep (some (n, s)) = none ↔
      ¬∃ t : Nat, iterate C t n ≤ Nat.sqrt n := by
  constructor
  · intro hf he
    rw [qStep_of_entry n s he] at hf
    cases hf
  · exact qStep_of_no_entry n s

theorem first_entry_spec (n : Nat)
    (h : ∃ t : Nat, iterate C t n ≤ Nat.sqrt n) :
    iterate C (Nat.find h) n ≤ Nat.sqrt n :=
  Nat.find_spec h

theorem first_entry_minimal (n : Nat)
    (h : ∃ t : Nat, iterate C t n ≤ Nat.sqrt n)
    (t : Nat) (ht : t < Nat.find h) :
    Nat.sqrt n < iterate C t n := by
  have hm := Nat.find_min h ht
  omega

/-- At one the first-passage time is zero, so the clock is unchanged. -/
theorem qStep_one (s : Nat) : qStep (some (1, s)) = some (1, s) := by
  have h : ∃ t : Nat, iterate C t 1 ≤ Nat.sqrt 1 :=
    ⟨0, by simp [iterate]⟩
  have hf : Nat.find h = 0 := by
    exact (Nat.find_eq_zero h).2 (by simp [iterate])
  rw [qStep_of_entry 1 s h, hf] <;> simp only [iterate, Nat.add_zero]

theorem qIter_none (k : Nat) : qIter k none = none := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [qIter, qStep_none] using ih

theorem qIter_one (k s : Nat) : qIter k (some (1, s)) = some (1, s) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [qIter, qStep_one] using ih

theorem qIter_add (a b : Nat) (state : ClockedState) :
    qIter (a + b) state = qIter b (qIter a state) := by
  induction a generalizing state with
  | zero => simp only [Nat.zero_add, qIter]
  | succ a ih =>
      simpa only [Nat.succ_add, qIter] using ih (qStep state)

theorem qIter_none_mono {k l : Nat} (hkl : k ≤ l)
    (state : ClockedState) (hk : qIter k state = none) :
    qIter l state = none := by
  have hl : l = k + (l - k) := by omega
  rw [hl, qIter_add, hk, qIter_none]

theorem C_positive (n : Nat) (hn : 0 < n) : 0 < C n := by
  unfold C
  split <;> omega

theorem iterate_C_positive (k n : Nat) (hn : 0 < n) :
    0 < iterate C k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (C n) (C_positive n hn)

theorem entry_exists_of_collatz (hC : Collatz) (n : Nat) (hn : 0 < n) :
    ∃ t : Nat, iterate C t n ≤ Nat.sqrt n := by
  obtain ⟨t, ht⟩ := hC n hn
  refine ⟨t, ?_⟩
  rw [ht]
  have hs : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
  omega

theorem qStep_positive_of_collatz (hC : Collatz) (n s : Nat) (hn : 0 < n) :
    ∃ m t : Nat, 0 < m ∧ qStep (some (n, s)) = some (m, t) := by
  have he := entry_exists_of_collatz hC n hn
  refine ⟨iterate C (Nat.find he) n, s + Nat.find he, ?_, ?_⟩
  · exact iterate_C_positive (Nat.find he) n hn
  · exact qStep_of_entry n s he

theorem qIter_positive_of_collatz (hC : Collatz) (k n s : Nat)
    (hn : 0 < n) :
    ∃ m t : Nat, 0 < m ∧ qIter k (some (n, s)) = some (m, t) := by
  induction k generalizing n s with
  | zero => exact ⟨n, s, hn, rfl⟩
  | succ k ih =>
      obtain ⟨m, t, hm, he⟩ := qStep_positive_of_collatz hC n s hn
      simpa only [qIter, he] using ih m t hm

theorem qIter_ne_none_of_collatz (hC : Collatz) (k n s : Nat)
    (hn : 0 < n) : qIter k (some (n, s)) ≠ none := by
  obtain ⟨m, t, hm, he⟩ := qIter_positive_of_collatz hC k n s hn
  rw [he]
  simp

noncomputable def harmonicWeight (i : Nat) : ℝ := 1 / ((i : ℝ) + 1)

/-- Exactly the harmonic source on the positive integers 1 through X. -/
noncomputable def harmonicMass (X : Nat) : ℝ :=
  ∑ i ∈ Finset.range X, harmonicWeight i

noncomputable def cemeteryTerm (k i : Nat) : ℝ :=
  if qIter k (some (i + 1, 0)) = none then harmonicWeight i else 0

noncomputable def cemeteryMass (k X : Nat) : ℝ :=
  (∑ i ∈ Finset.range X, cemeteryTerm k i) / harmonicMass X

theorem harmonicWeight_positive (i : Nat) : 0 < harmonicWeight i := by
  unfold harmonicWeight
  positivity

theorem harmonicMass_nonnegative (X : Nat) : 0 ≤ harmonicMass X := by
  unfold harmonicMass
  apply Finset.sum_nonneg
  intro i hi
  exact le_of_lt (harmonicWeight_positive i)

theorem harmonicMass_positive (X : Nat) (hX : 0 < X) :
    0 < harmonicMass X := by
  have hmem : 0 ∈ Finset.range X := Finset.mem_range.mpr hX
  have hbound : harmonicWeight 0 ≤ harmonicMass X := by
    unfold harmonicMass
    exact Finset.single_le_sum
      (fun i _ => le_of_lt (harmonicWeight_positive i)) hmem
  exact lt_of_lt_of_le (harmonicWeight_positive 0) hbound

theorem cemeteryTerm_nonnegative (k i : Nat) : 0 ≤ cemeteryTerm k i := by
  classical
  unfold cemeteryTerm
  split_ifs
  · exact le_of_lt (harmonicWeight_positive i)
  · exact le_rfl

theorem cemeteryTerm_le_weight (k i : Nat) :
    cemeteryTerm k i ≤ harmonicWeight i := by
  classical
  unfold cemeteryTerm
  split_ifs
  · exact le_rfl
  · exact le_of_lt (harmonicWeight_positive i)

theorem cemeteryTerm_monotone (i : Nat) : Monotone (fun k => cemeteryTerm k i) := by
  classical
  intro k l hkl
  change cemeteryTerm k i ≤ cemeteryTerm l i
  by_cases hk : qIter k (some (i + 1, 0)) = none
  · have hl := qIter_none_mono hkl (some (i + 1, 0)) hk
    simp [cemeteryTerm, hk, hl]
  · have ht : cemeteryTerm k i = 0 := by simp only [cemeteryTerm, hk, if_false]
    rw [ht]
    exact cemeteryTerm_nonnegative l i

theorem cemeteryMass_nonnegative (k X : Nat) : 0 ≤ cemeteryMass k X := by
  unfold cemeteryMass
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro i hi
    exact cemeteryTerm_nonnegative k i
  · exact harmonicMass_nonnegative X

theorem cemeteryMass_le_one (k X : Nat) : cemeteryMass k X ≤ 1 := by
  cases X with
  | zero => simp [cemeteryMass]
  | succ X =>
      have hH : 0 < harmonicMass (X + 1) :=
        harmonicMass_positive (X + 1) (Nat.succ_pos X)
      unfold cemeteryMass
      apply (div_le_iff₀ hH).2
      have hsum : (∑ i ∈ Finset.range (X + 1), cemeteryTerm k i) ≤
          harmonicMass (X + 1) := by
        unfold harmonicMass
        apply Finset.sum_le_sum
        intro i hi
        exact cemeteryTerm_le_weight k i
      simpa only [one_mul] using hsum

theorem cemeteryMass_monotone (X : Nat) : Monotone (fun k => cemeteryMass k X) := by
  intro k l hkl
  unfold cemeteryMass
  apply div_le_div_of_nonneg_right
  · apply Finset.sum_le_sum
    intro i hi
    exact cemeteryTerm_monotone i hkl
  · exact harmonicMass_nonnegative X

theorem cemeteryTerm_zero_of_collatz (hC : Collatz) (k i : Nat) :
    cemeteryTerm k i = 0 := by
  classical
  have hn := qIter_ne_none_of_collatz hC k (i + 1) 0 (Nat.succ_pos i)
  simp only [cemeteryTerm, hn, if_false]

theorem cemeteryMass_zero_of_collatz (hC : Collatz) (k X : Nat) :
    cemeteryMass k X = 0 := by
  simp [cemeteryMass, cemeteryTerm_zero_of_collatz hC]

/-- A passing finite certificate eliminates every positive clocked failure. -/
theorem WITNESS_CLOCKED_RESTART_LIVE {d : Nat} (W : Witness d)
    (hW : check W = true) (k n s : Nat) (hn : 0 < n) :
    ∃ m t : Nat, 0 < m ∧ qIter k (some (n, s)) = some (m, t) :=
  qIter_positive_of_collatz (CHECKER_SOUND W hW) k n s hn

/-- All original harmonic cemetery masses vanish, at every depth and cutoff. -/
theorem WITNESS_CEMETERY_MASS_ZERO {d : Nat} (W : Witness d)
    (hW : check W = true) (k X : Nat) : cemeteryMass k X = 0 :=
  cemeteryMass_zero_of_collatz (CHECKER_SOUND W hW) k X

end CollatzFiniteWitness.FrontierA
