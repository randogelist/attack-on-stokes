import CollatzDeltaOne.Spine.Steering

/-! A sufficient purely integral test for the fixed-layer mass inequality.
It uses every predecessor with exactly Q odd steps. The schedules in
NC41 form a subset. None of the large constants are enumerated. -/
namespace CollatzDeltaOne
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

private def selectedAt (q t : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter fun n => Inverse.odds t n = q

def selected (i : Fin cells) : Finset ℕ :=
  selectedAt Q depth (row i)

-- Keep the entire integer test behind one definition. At specialization
-- both occurrences are exactly countAt Q L (row i).
private def countAt (q l : ℕ) (s : Finset ℕ) : Prop :=
  (3*3^q-1) * (2*l)^q ≤ 2*(3^q)^3 * (selectedAt q (2*(q*l)) s).card

def WindowCount : Prop :=
  ∀ i : Fin cells, countAt Q L (row i)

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

private theorem selected_le (q t : ℕ) (s : Finset ℕ) :
    ((selectedAt q t s).card : ℝ) * ((3:ℝ)^q / 2^t) ≤
      ∑ n ∈ s, Inverse.factor t n := by
  calc
    _ = ∑ _n ∈ selectedAt q t s, ((3:ℝ)^q / 2^t) := by
      rw [sum_const, nsmul_eq_mul]
    _ = ∑ n ∈ selectedAt q t s, Inverse.factor t n := by
      refine sum_congr rfl fun n hn => ?_
      simp only [selectedAt, mem_filter] at hn
      rw [Inverse.factor, hn.2]
    _ ≤ ∑ n ∈ s, Inverse.factor t n :=
      sum_le_sum_of_subset_of_nonneg (show selectedAt q t s ⊆ s from filter_subset _ _)
        (fun n _ _ => Inverse.factor_nonneg t n)

-- The casts, scaling and finite sum manipulation all take place with
-- variable exponents. No tactics have to unfold the fixed depth or row.
private theorem row_transfer (q l : ℕ) (s : Finset ℕ) (h : countAt q l s) :
    (3 * (cellsAt q : ℝ) - 1) * ((2 * (l:ℝ))^q / 4^(q*l)) ≤
      2 * (cellsAt q : ℝ)^2 * (∑ n ∈ s, Inverse.factor (depthAt q l) n) := by
  unfold cellsAt depthAt
  have hc := scale q l (selectedAt q (2*(q*l)) s).card h
  exact hc.trans (mul_le_mul_of_nonneg_left (selected_le q (2*(q*l)) s)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _)))

theorem row_of_window (h : WindowCount) : RowBound :=
  fun i => row_transfer Q L (row i) (h i)

end CollatzDeltaOne
