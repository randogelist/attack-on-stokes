import OZDI_asym.main
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-! A separate optional consequence. No growth rate for the schedule is asserted. -/

namespace Secondgen.Admission

open Filter OZDIAsym

/-- All tests in all batches strictly below d(r) clear the same numerical
threshold at shift r. The batch sequence need not be nested. -/
theorem OZDI_asym_growing (S : ℕ → Finset Test) :
    ∃ d : ℕ → ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      ∀ r j : ℕ, j < d r → Clears (S j) r := by
  classical
  have hex : ∀ n : ℕ, ∃ t : ℕ, ∀ r ≥ t, ∀ j ≤ n, Clears (S j) r := by
    intro n
    have h : ∀ᶠ r : ℕ in atTop, ∀ j ∈ Finset.range (n + 1), Clears (S j) r :=
      (eventually_all_finset (Finset.range (n + 1))
        (p := fun j r => Clears (S j) r)).mpr (fun j _ => finite_tail (S j))
    obtain ⟨t, ht⟩ := eventually_atTop.mp h
    exact ⟨t, fun r hr j hj => ht r hr j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  let cut (n : ℕ) := Classical.choose (hex n)
  have hcut (n : ℕ) : ∀ r ≥ cut n, ∀ j ≤ n, Clears (S j) r :=
    Classical.choose_spec (hex n)
  let ready (r : ℕ) := (Finset.range r).filter fun n => cut n ≤ r
  let d (r : ℕ) := (ready r).sup Nat.succ
  have hd : Monotone d := by
    intro a b hab
    apply Finset.sup_le
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    exact Finset.le_sup (f := Nat.succ) (s := ready b) (b := n)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hn1) hab), hn2.trans hab⟩)
  refine ⟨d, hd, tendsto_atTop_atTop_of_monotone hd ?_, ?_⟩
  · intro j
    let r := max (j + 1) (cut j)
    have hj : j ∈ ready r :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)), le_max_right _ _⟩
    exact ⟨r, (Nat.le_succ j).trans (Finset.le_sup (f := Nat.succ) hj)⟩
  · intro r j hj
    by_contra hbad
    have hle : d r ≤ j := by
      apply Finset.sup_le
      intro n hn
      apply Nat.succ_le_of_lt
      exact lt_of_not_ge (fun hjn => hbad (hcut n r (Finset.mem_filter.mp hn).2 j hjn))
    exact (not_lt_of_ge hle) hj

end Secondgen.Admission
