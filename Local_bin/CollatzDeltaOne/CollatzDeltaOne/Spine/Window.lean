import CollatzDeltaOne.Spine.Steering

/-! A sufficient purely integral test for the fixed-layer mass inequality.
It uses every predecessor with exactly Q odd steps. The schedules in
NC41 form a subset. None of the large constants are enumerated. -/
namespace CollatzDeltaOne
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

def selected (i : Fin cells) : Finset ℕ :=
  (row i).filter fun n => Inverse.odds depth n = Q

def WindowCount : Prop :=
  ∀ i : Fin cells, (3*cells-1) * (2*L)^Q ≤ 2*cells^3 * (selected i).card

private theorem scale (q l c : ℕ)
    (h : (3*3^q-1) * (2*l)^q ≤ 2*(3^q)^3 * c) :
    (3 * ((3^q : ℕ) : ℝ) - 1) * ((2 * (l:ℝ))^q / 4^(q*l)) ≤
      2 * ((3^q : ℕ) : ℝ)^2 * ((c:ℝ) * (3^q / 2^(2*(q*l)))) := by
  have hp : (1:ℕ) ≤ 3 * 3^q :=
    Nat.succ_le_of_lt (by positivity : 0 < (3:ℕ) * 3^q)
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_sub hp] at hc
  push_cast at hc ⊢
  rw [pow_mul (2:ℝ) 2 (q*l), show (2:ℝ)^2 = 4 by norm_num]
  calc
    _ = ((3 * (3:ℝ)^q - 1) * (2 * (l:ℝ))^q) / 4^(q*l) := by ring
    _ ≤ (2 * ((3:ℝ)^q)^3 * (c:ℝ)) / 4^(q*l) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by ring

private theorem selected_le (i : Fin cells) :
    ((selected i).card : ℝ) * ((3:ℝ)^Q / 2^depth) ≤ rowMass i := by
  calc
    _ = ∑ _n ∈ selected i, ((3:ℝ)^Q / 2^depth) := by
      rw [sum_const, nsmul_eq_mul]
    _ = ∑ n ∈ selected i, Inverse.factor depth n := by
      refine sum_congr rfl fun n hn => ?_
      simp only [selected, mem_filter] at hn
      rw [Inverse.factor, hn.2]
    _ ≤ rowMass i := by
      have hs : selected i ⊆ row i := filter_subset _ _
      unfold rowMass
      exact sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => Inverse.factor_nonneg depth n)

theorem row_of_window (h : WindowCount) : RowBound := by
  intro i
  exact (scale Q L (selected i).card (h i)).trans
    (mul_le_mul_of_nonneg_left (selected_le i)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (cells : ℝ))))

end CollatzDeltaOne
