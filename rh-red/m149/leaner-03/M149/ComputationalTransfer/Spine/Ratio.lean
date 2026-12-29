import M149.ComputationalTransfer.Spine.Limit

/-! Exact equivalence between the natural-number comparison and its real ratio. -/
set_option autoImplicit false

namespace M149.ComputationalTransfer

def AllRatios (P : ℕ → Bool) : Prop :=
  ∀ q n : ℕ, Admissible q n → ratio P q n ≤ 1

theorem ratio_le_one_iff (P : ℕ → Bool) (q n : ℕ) :
    ratio P q n ≤ 1 ↔ A q n ≤ cappedB P q n := by
  have hp : (0 : ℝ) < (U q (cap P (n * (n + q))) : ℝ) :=
    Nat.cast_pos.mpr (u_pos _ _)
  unfold ratio M149.A cappedB
  rw [div_le_iff₀ (pow_pos hp 4), one_mul]
  rw [← Nat.cast_pow, Nat.cast_le]

theorem ratios_iff_checks (P : ℕ → Bool) : AllRatios P ↔ Checks P := by
  simp only [AllRatios, Checks, ratio_le_one_iff]

theorem ratios_iff_comparisons (P : ℕ → Bool) :
    AllRatios P ↔ M149.Comparisons ∧ ∀ k, P k = true :=
  (ratios_iff_checks P).trans (checks_iff_comparisons P)

end M149.ComputationalTransfer
