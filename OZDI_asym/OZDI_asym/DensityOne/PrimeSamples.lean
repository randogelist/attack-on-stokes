import OZDI_asym.DensityOne.SmallPrimes
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Separated logarithmic interpolation nodes at the selected primes. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem log_integer_gap {p q s : ℕ} (hp : 0 < p) (hpq : p < q) (hqs : q ≤ s) :
    1 / (s : ℝ) ≤ Real.log (q : ℝ) - Real.log (p : ℝ) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (hp.trans hpq)
  have hstep : (p : ℝ) + 1 ≤ (q : ℝ) := by
    exact_mod_cast (show p + 1 ≤ q from hpq)
  have hdiv : (p : ℝ) / q + 1 / (q : ℝ) ≤ 1 := by
    rw [← add_div, div_le_iff₀ hq', one_mul]
    exact hstep
  have hl := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  rw [Real.log_div hp'.ne' hq'.ne'] at hl
  have hinv : 1 / (s : ℝ) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le hq' (Nat.cast_le.mpr hqs)
  linarith only [hdiv, hl, hinv]

/-- Take one logarithmic node per label. All nodes lie in [0,s] and
distinct nodes are at least 1/s apart. -/
theorem prime_samples {t s : ℕ} (hL : (t + 2) ^ 6 ≤ s) :
    ∃ Z : Finset ℝ, Z.card = (t + 1) ^ 2 ∧
      (∀ x ∈ Z, 0 ≤ x ∧ x ≤ (s : ℝ)) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 1 / (s : ℝ) ≤ |x - y|) ∧
      ∀ x ∈ Z, ∃ p : Nat.Primes, p.val ≤ (t + 2) ^ 6 ∧ x = Real.log p.val := by
  classical
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (smallPrimes_card t)
  have hprime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primesLE (hT hp)
  have hle (p : ℕ) (hp : p ∈ T) : p ≤ s := (Nat.le_of_mem_primesLE (hT hp)).trans hL
  let node : ℕ → ℝ := fun p => Real.log (p : ℝ)
  have hinj : Set.InjOn node (T : Set ℕ) := by
    intro p hp q hq he
    have heq : (p : ℝ) = (q : ℝ) :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (hprime p hp).pos))
        (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (hprime q hq).pos)) he
    exact Nat.cast_injective heq
  refine ⟨T.image node, (Finset.card_image_of_injOn hinj).trans hcard, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Real.log_nonneg (Nat.one_le_cast.mpr (hprime p hp).pos),
      (Real.log_le_self (Nat.cast_nonneg p)).trans (Nat.cast_le.mpr (hle p hp))⟩
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hne : p ≠ q := fun he => hxy (congrArg node he)
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · rw [abs_sub_comm]
      exact (log_integer_gap (hprime p hp).pos hpq (hle q hq)).trans (le_abs_self _)
    · exact (log_integer_gap (hprime q hq).pos hqp (hle p hp)).trans (le_abs_self _)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨p, hprime p hp⟩, Nat.le_of_mem_primesLE (hT hp), rfl⟩

end Secondgen.Admission.OZDIAsym.DensityOne

end
