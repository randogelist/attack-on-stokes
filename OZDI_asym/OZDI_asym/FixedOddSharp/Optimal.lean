import OZDI_asym.FixedOdd
import Mathlib.Tactic.Linarith

/-! A sharp linear height threshold from a uniform lower bound and odd-order obstructions. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

/-- Slopes whose height bound is valid for all sufficiently large orders. -/
def linearHeights (C : ℕ → ℝ → Prop) : Set ℝ :=
  {a | ∃ N : ℕ, ∀ n ≥ N, C n (a * (n : ℝ))}

/-- Every slope below one half works eventually. Above one half, arbitrarily
large odd orders fail. This determines the supremum without deciding membership
of the boundary slope. -/
theorem optimal_height (C : ℕ → ℝ → Prop)
    (hmono : ∀ (n : ℕ) (u v : ℝ), u ≤ v → C n v → C n u)
    (hl : ∀ n : ℕ, 20 ≤ n → C n ((n : ℝ) / 2 - 1))
    (hu : ∀ m : ℕ, 20 ≤ 2 * m + 1 →
      ¬ C (2 * m + 1) ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2)) :
    (∀ a : ℝ, a < 1 / 2 → a ∈ linearHeights C) ∧
    (∀ a : ℝ, 1 / 2 < a → ∀ N : ℕ, ∃ n ≥ N, Odd n ∧ ¬ C n (a * (n : ℝ))) ∧
    IsLUB (linearHeights C) (1 / 2 : ℝ) := by
  have gap (d : ℝ) (hd : 0 < d) :
      ∃ K : ℕ, ∀ n ≥ K, 1 < d * (n : ℝ) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / d)
    refine ⟨K, fun n hn => ?_⟩
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp (hK.trans_le (Nat.cast_le.mpr hn))
  have below : ∀ a : ℝ, a < 1 / 2 → a ∈ linearHeights C := by
    intro a ha
    obtain ⟨K, hK⟩ := gap (1 / 2 - a) (sub_pos.mpr ha)
    refine ⟨max 20 K, ?_⟩
    intro n hn
    obtain ⟨hn20, hnK⟩ := max_le_iff.mp hn
    refine hmono n _ _ ?_ (hl n hn20)
    nlinarith only [hK n hnK]
  have above : ∀ a : ℝ, 1 / 2 < a → ∀ N : ℕ,
      ∃ n ≥ N, Odd n ∧ ¬ C n (a * (n : ℝ)) := by
    intro a ha N
    obtain ⟨K, hK⟩ := gap (a - 1 / 2) (sub_pos.mpr ha)
    let m := N + K + 20
    have hm : 20 ≤ 2 * m + 1 := by unfold m; omega
    have hk : K ≤ 2 * m + 1 := by unfold m; omega
    have hn : N ≤ 2 * m + 1 := by unfold m; omega
    refine ⟨2 * m + 1, hn, ⟨m, rfl⟩, ?_⟩
    intro hC
    apply hu m hm
    refine hmono (2 * m + 1) _ _ ?_ hC
    nlinarith only [hK (2 * m + 1) hk]
  refine ⟨below, above, ?_, ?_⟩
  · intro a ha
    apply le_of_not_gt
    intro h
    obtain ⟨N, hN⟩ := ha
    obtain ⟨n, hn, _, hfail⟩ := above a h N
    exact hfail (hN n hn)
  · intro b hb
    apply le_of_not_gt
    intro h
    have hmid : (b + 1 / 2) / 2 < 1 / 2 := by linarith only [h]
    have hle : (b + 1 / 2) / 2 ≤ b := hb (below _ hmid)
    linarith only [h, hle]

end Secondgen.Admission.FixedOdd

end
