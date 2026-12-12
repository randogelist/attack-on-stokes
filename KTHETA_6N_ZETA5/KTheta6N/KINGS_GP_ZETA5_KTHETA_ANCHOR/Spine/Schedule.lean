import Mathlib.Data.Nat.Find
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Farey
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.TwoDirections
import Mathlib.Analysis.SpecificLimits.Basic

/-! The integer version of the ceiling in §32. It uses no real logarithm. -/

namespace KThetaAnchor.Schedule
open Filter Anchor TwoDirections
noncomputable section

def cost (j : ℕ) : ℕ := 2^(4*j+16) * (j+2)^2

private theorem feasible (j : ℕ) : ∃ k : ℕ, cost j ≤ 2^(124*k) := by
  refine ⟨cost j, ?_⟩
  have h (i : ℕ) : i + 1 ≤ 2^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  exact le_trans (by omega : cost j ≤ 124*cost j+1) (h _)

/-- Least even order whose 62n bits cover the prescribed accuracy. -/
def order (j : ℕ) : ℕ := 2 * Nat.find (feasible j)

theorem enough (j : ℕ) : cost j ≤ 2^(62*order j) := by
  rw [order, ← Nat.mul_assoc]
  exact Nat.find_spec (feasible j)

/-- Adjacent caps can keep the same determinant order or take exactly one
even step. The estimate uses only integer inequalities. -/
theorem order_step (j : ℕ) :
    order (j+1) = order j ∨ order (j+1) = order j + 2 := by
  have hlo : cost j ≤ cost (j+1) := by
    unfold cost
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (Nat.pow_le_pow_left (by omega) _)
  have hhi : cost (j+1) ≤ cost j * 2^124 := by
    unfold cost
    rw [show 4*(j+1)+16 = (4*j+16)+4 by omega, pow_add]
    calc
      _ ≤ 2^(4*j+16) * 2^4 * (2*(j+2))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2^(4*j+16) * (j+2)^2 * 64 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
  have h₁ : Nat.find (feasible j) ≤ Nat.find (feasible (j+1)) :=
    Nat.find_min' (feasible j) (hlo.trans (Nat.find_spec (feasible (j+1))))
  have h₂ : Nat.find (feasible (j+1)) ≤ Nat.find (feasible j) + 1 := by
    apply Nat.find_min' (feasible (j+1))
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    exact hhi.trans (Nat.mul_le_mul_right _ (Nat.find_spec (feasible j)))
  unfold order
  omega

theorem order_tendsto : Tendsto order atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro N
  filter_upwards [eventually_ge_atTop (62*N)] with j hj
  have he : (2 : ℕ)^(4*j+16) ≤ 2^(62*order j) :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (j+2)^2)) (enough j)
  by_contra hn
  exact (not_lt_of_ge he)
    (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (by omega))

theorem enough_real (j : ℕ) :
    (cap j : ℝ)^2 * ((j : ℝ)+2)^2 ≤ (2 : ℝ)^(62*order j) := by
  have h : (2 : ℝ)^(4*j+16) * ((j : ℝ)+2)^2 ≤ (2 : ℝ)^(62*order j) := by
    have hu := enough j
    unfold cost at hu
    exact_mod_cast hu
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
  unfold cap
  push_cast
  rw [mul_pow, pow_add, pow_mul]
  have hid : ((4 : ℝ)^j)^2 = ((2 : ℝ)^4)^j := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  rw [hid, mul_comm (((2:ℝ)^4) ^ j)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem readout {x : ℝ} {l u : ℕ → ℚ}
    (h : ∀ᶠ n in atTop, (l n : ℝ) < x ∧ x < (u n : ℝ) ∧
      x - l n < 1 / (2 : ℝ)^(62*n) ∧ (u n : ℝ) - x < 1 / (2 : ℝ)^(62*n)) :
    Readout x (l ∘ order) (u ∘ order) := by
  apply readout_of_square_bound
  obtain ⟨N,hN⟩ := eventually_atTop.1 (order_tendsto.eventually h)
  refine ⟨N, ?_⟩
  intro j hj
  have hb : (0 : ℝ) < cap j := by
    exact_mod_cast (show (0 : ℤ) < cap j from cap_ge_one j)
  have aux (t : ℝ) (ht : t < 1 / (2 : ℝ)^(62*order j)) :
      (cap j : ℝ)^2 * t < 1 / ((j : ℝ)+2)^2 := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ht (pow_pos hb 2)) ?_
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact enough_real j
  obtain ⟨hl,hu,hl',hu'⟩ := hN j hj
  exact ⟨hl.le, hu.le, aux _ hl', aux _ hu'⟩

/-- Rational zeros of the two opposite slopes. -/
def lo (p s q t : ℚ) : ℚ := min (-p / s) (-q / t)
def hi (p s q t : ℚ) : ℚ := max (-p / s) (-q / t)

theorem zeros {n : ℕ} {x : ℝ} {p s q t : ℚ}
    (he : Encloses n x p s q t) (hs : 0 < s) (ht : t < 0)
    (hp : 0 < value p s x) (hq : 0 < value q t x) :
    (lo p s q t : ℝ) < x ∧ x < (hi p s q t : ℝ) ∧
    x - lo p s q t < 1 / (2 : ℝ)^(62*n) ∧
    (hi p s q t : ℝ) - x < 1 / (2 : ℝ)^(62*n) := by
  obtain ⟨l,u,_,_,hl,hu,hcut⟩ := he
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have ht' : (t : ℝ) < 0 := by exact_mod_cast ht
  unfold value at hp hq hcut
  have h₁ : ((-p / s : ℚ) : ℝ) < x := by
    push_cast
    exact (div_lt_iff₀ hs').2 (by linarith)
  have h₂ : x < ((-q / t : ℚ) : ℝ) := by
    push_cast
    exact (lt_div_iff_of_neg ht').2 (by linarith)
  have hor : -p/s ≤ -q/t := by exact_mod_cast (h₁.trans h₂).le
  have hl' : (l : ℝ) ≤ ((-p / s : ℚ) : ℝ) := by
    refine (hcut _ ?_ ?_).1
    · push_cast
      rw [mul_div_cancel₀ _ hs'.ne']
      simp
    · linarith [mul_pos_of_neg_of_neg ht' (sub_neg.mpr h₁)]
  have hu' : ((-q / t : ℚ) : ℝ) ≤ (u : ℝ) := by
    refine (hcut _ ?_ ?_).2
    · linarith [mul_pos hs' (sub_pos.mpr h₂)]
    · push_cast
      rw [mul_div_cancel₀ _ ht'.ne]
      simp
  rw [lo, hi, min_eq_left hor, max_eq_right hor]
  exact ⟨h₁,h₂,(sub_le_sub_left hl' x).trans_lt hl,(sub_le_sub_right hu' x).trans_lt hu⟩

end
end KThetaAnchor.Schedule
