import FRONTIER_PRIME.Spine.Sift
/-! An error bound at the fourth power of the level pays for the full double
sum. Neither the number of indices nor a bound for the coefficients is free. -/
namespace FrontierPrime

theorem Plan.level_pos {X : ℕ} (p : Plan X) : 1 ≤ p.level :=
  (p.support 1 p.one).2

theorem Plan.card_le {X : ℕ} (p : Plan X) : p.D.card ≤ p.level := by
  have hsub : p.D ⊆ Finset.Icc 1 p.level :=
    fun d hd => Finset.mem_Icc.mpr (p.support d hd)
  simpa [Nat.card_Icc] using Finset.card_le_card hsub

theorem Plan.error {X : ℕ} (p : Plan X) {E : ℕ → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ d ∈ p.D, ∀ e ∈ p.D, (p.level : ℝ)^4 * |E d e| ≤ B) :
    sieveError p.D p.w E ≤ B := by
  have hs : (0 : ℝ) < p.level := Nat.cast_pos.mpr p.level_pos
  have hc : (p.D.card : ℝ) ≤ p.level := by exact_mod_cast p.card_le
  have hw (i : ℕ) (hi : i ∈ p.D) : |p.w i| ≤ (p.level : ℝ) :=
    (p.coeff i hi).trans (by exact_mod_cast (p.support i hi).2)
  have he (d : ℕ) (hd : d ∈ p.D) (e : ℕ) (he : e ∈ p.D) :
      |p.w d| * |p.w e| * |E d e| ≤ B / (p.level : ℝ)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hw d hd) (hw e he) (abs_nonneg _) hs.le) (abs_nonneg _)) ?_
    apply (le_div_iff₀ (pow_pos hs 2)).mpr
    calc
      ((p.level : ℝ) * (p.level : ℝ) * |E d e|) * (p.level : ℝ)^2
          = (p.level : ℝ)^4 * |E d e| := by ring
      _ ≤ B := h d hd e he
  unfold sieveError
  calc
    _ ≤ ∑ _d ∈ p.D, ∑ _e ∈ p.D, B / (p.level : ℝ)^2 :=
      Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he' => he d hd e he'
    _ = ((p.D.card : ℝ) * (p.D.card : ℝ)) * (B / (p.level : ℝ)^2) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ((p.level : ℝ) * (p.level : ℝ)) * (B / (p.level : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (mul_self_le_mul_self (Nat.cast_nonneg _) hc)
        (by positivity)
    _ = B := by field_simp <;> ring

end FrontierPrime
