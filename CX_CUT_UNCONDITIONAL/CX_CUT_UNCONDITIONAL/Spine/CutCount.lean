import UniversalRows

/-! Counting the surviving cut indices via their largest element. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open Finset

def cutPoints (k : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2^k : ℕ)).filter (fun n => (n-1)^9 < 3^(4*k))

private theorem cutPoints_pow_nine (k : ℕ) :
    (cutPoints k).card ^ 9 ≤ 3^(4*k) := by
  by_cases hs : (cutPoints k).Nonempty
  · let m := (cutPoints k).max' hs
    have hm : m ∈ cutPoints k := Finset.max'_mem _ hs
    have sub : cutPoints k ⊆ Finset.Icc 2 m := by
      intro n hn
      have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      exact Finset.mem_Icc.mpr ⟨lo, Finset.le_max' _ _ hn⟩
    have hc : (cutPoints k).card ≤ m - 1 := by
      apply (Finset.card_le_card sub).trans
      rw [Nat.card_Icc] <;> omega
    exact (Nat.pow_le_pow_left hc 9).trans (Finset.mem_filter.mp hm).2.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

theorem cutPoints_card (k : ℕ) :
    ((cutPoints k).card : ℝ) ≤ (49/30 : ℝ)^k := by
  have base : (3 : ℕ)^4 * 30^9 ≤ 49^9 := by decide
  have h9 : ((cutPoints k).card * 30^k)^9 ≤ (49^k)^9 := by
    calc
      _ = (cutPoints k).card ^ 9 * (30^k)^9 := mul_pow _ _ _
      _ ≤ 3^(4*k) * (30^k)^9 := Nat.mul_le_mul_right _ (cutPoints_pow_nine k)
      _ = (3^4 * 30^9)^k := by
        rw [pow_mul, mul_pow, pow_right_comm (30 : ℕ) k 9]
      _ ≤ (49^9)^k := Nat.pow_le_pow_left base k
      _ = (49^k)^9 := pow_right_comm _ _ _
  have hn : (cutPoints k).card * 30^k ≤ 49^k := by
    by_contra! h
    exact (not_lt_of_ge h9) (pow_lt_pow_left₀ h (Nat.zero_le _) (by decide))
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast hn

end CutConstruction
end
