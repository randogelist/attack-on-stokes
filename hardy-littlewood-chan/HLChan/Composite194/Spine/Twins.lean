import HLChan.Composite194.Spine.Rows

/-! The exact cell and square multiplicity in the B=4 specialization of §50.5. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

private theorem admissible_two : gapAdmissible 2 {2} := by
  intro p hp _
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hp
  have he : p = 2 := by omega
  subst p
  decide

private theorem twin_gap {i : ℕ} (hi : i ∈ Finset.Ico 1 4)
    (ha : gapAdmissible 2 {i}) : i = 2 := by
  have hr := ha 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) Nat.prime_two
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with h | h | h
  · subst i
    exact False.elim ((by decide : ¬ ((insert 0 ({1} : Finset ℕ)).image
      (fun a => a % 2)).card < 2) hr)
  · exact h
  · subst i
    exact False.elim ((by decide : ¬ ((insert 0 ({3} : Finset ℕ)).image
      (fun a => a % 2)).card < 2) hr)

theorem twin_cells {t : ℕ} (ht : 5 ≤ t) :
    cells 2 t 4 = {(({2} : Finset ℕ), 0)} := by
  ext z
  rcases z with ⟨s, j⟩
  rw [Finset.mem_singleton, cells]
  constructor
  · intro hz
    obtain ⟨hpair, hlt, ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hpair).1
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 from hc)
    have hi := twin_gap (hs (Finset.mem_singleton_self i)) ha
    have hj : j = 0 := by
      change j * t + diameter {i} < 4 at hlt
      by_contra hn
      have hh := Nat.mul_le_mul_right t (show 1 ≤ j by omega)
      rw [one_mul] at hh
      omega
    rw [hi, hj]
  · intro he
    rw [he]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨?_, by decide⟩, by decide⟩, ?_, admissible_two⟩
    · exact Finset.singleton_subset_iff.mpr (by decide)
    · simp [diameter]

def twinRow (t : ℕ) : ℤ := otherRow 2 t 4 1 {2}

/-- 2! orderings times two translates, both using the same representative. -/
theorem twin_numerator {t : ℕ} (ht : 5 ≤ t) :
    numerator 2 t 4 = 4 * (twinRow t ^ 2).toNat := by
  have hn : ¬ wide 2 t 4 := by
    intro h
    have hh := h.2
    nlinarith
  have hm : multiplicity t 4 ({2}, 0) = 2 := by
    simp [multiplicity, diameter, min_eq_right (show 2 ≤ t by omega)]
  have he : signedRow 2 t 4 ({2}, 0) = twinRow t := by
    simp [signedRow, hn, twinRow]
  rw [numerator, twin_cells ht, Finset.sum_singleton, hm, he,
    show Nat.factorial 2 = 2 by decide]
  ring

theorem twin_test_of_arith (h : ARITH_194) (j : ℕ) (hj : 1 ≤ j) :
    ∃ n : ℕ, ∀ t : ℕ, n ≤ t →
      (4 * (twinRow t ^ 2).toNat) ^ j ≤ t ^ 2 * denominator 2 t 4 ^ j := by
  obtain ⟨n, hn⟩ := h 2 le_rfl j hj
  refine ⟨max n 5, ?_⟩
  intro t ht
  have ht' := (le_max_right n 5).trans ht
  rw [← twin_numerator ht']
  exact hn t ((le_max_left n 5).trans ht) (by omega) 4 (by decide) (by nlinarith)
    ⟨2, by decide⟩

end MasterPackage.HardyLittlewood.Composite194
