import CX_CUT_UNCONDITIONAL.Spine.CutCount
import CX_CUT_UNCONDITIONAL.Spine.LagEnergy
import CX_CUT_UNCONDITIONAL.Spine.LocalCoeff

/-! A bound for each selected row, retaining the original cut and pole correction. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment Finset

private theorem weighted_lag (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt x * |lag k (13 * Real.log x)| ≤ (k : ℝ) * x^7 := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have he : Real.exp (13 * Real.log x) = x^13 := by
    calc
      _ = Real.exp (Real.log (x^13)) := by rw [Real.log_pow]; norm_num
      _ = _ := Real.exp_log (by positivity)
  have h := lag_sq_exp k (13 * Real.log x) (mul_nonneg (by norm_num) (Real.log_nonneg hx))
  rw [he] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hp.le, sq_abs]
  exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by ring)

private theorem picked_part (S : Registry) (u k n : ℕ) (hn : n ∈ cutPoints k) :
    |part (pick S u) k n| ≤ ((pick S u).cost : ℝ) * (k : ℝ)^2 := by
  obtain ⟨hint,hcut⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hint
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one h1
  have hlog : Real.log (n : ℝ) ≤ (k : ℝ) := by
    have h2 : Real.log 2 ≤ 1 := by
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hl
      exact hl
    calc
      _ ≤ Real.log ((2 : ℝ)^k) := Real.log_le_log hp (by exact_mod_cast hhi)
      _ = (k : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) h2
  simp only [part, oneCut, cut, if_pos hcut]
  rw [abs_mul, abs_div, abs_of_pos (pow_pos hp 7), div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hp 7)).mpr
  calc
    _ ≤ ((pick S u).cost : ℝ) * Real.sqrt n * Real.log n * |lag k (13 * Real.log n)| :=
      mul_le_mul_of_nonneg_right (pick_coeff_bound S u k n hlo) (abs_nonneg _)
    _ = ((pick S u).cost : ℝ) * Real.log n *
        (Real.sqrt n * |lag k (13 * Real.log n)|) := by ring
    _ ≤ ((pick S u).cost : ℝ) * k * ((k : ℝ) * (n : ℝ)^7) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
        (weighted_lag k _ h1) (by positivity) (by positivity)
    _ = _ := by ring

private theorem cut_sum_eq (r : Row) (k : ℕ) :
    (∑ n ∈ Icc 2 (2^k), part r k n) = ∑ n ∈ cutPoints k, part r k n := by
  rw [cutPoints, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro n _
  split_ifs with h
  · rfl
  · simp [part, oneCut, cut, h]

private theorem picked_sum (S : Registry) (u k : ℕ) :
    |∑ n ∈ Icc 2 (2^k), part (pick S u) k n| ≤
      (49/30 : ℝ)^k * (((pick S u).cost : ℝ) * (k : ℝ)^2) := by
  rw [cut_sum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun n hn => picked_part S u k n hn)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cutPoints_card k) (by positivity)

theorem cut_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  obtain ⟨la,ua⟩ := abs_le.mp (le_refl |a|)
  obtain ⟨lb,ub⟩ := abs_le.mp (le_refl |b|)
  exact abs_le.mpr ⟨by linarith only [la,ub], by linarith only [ua,lb]⟩

private theorem pole_bound (b : Bool) (k : ℕ) :
    |if b then correction k else 0| ≤ 4 * (49/30 : ℝ)^k := by
  split_ifs
  · have h1 : 1 ≤ (49/30 : ℝ)^k := one_le_pow₀ (by norm_num)
    have h2 : |(-6/7 : ℝ)^k| ≤ (49/30 : ℝ)^k := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by norm_num) _
    have h3 : |(-7/6 : ℝ)^k| ≤ (49/30 : ℝ)^k := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by norm_num) _
    unfold correction
    apply (cut_abs_sub _ _).trans
    apply (add_le_add (cut_abs_sub _ _) h3).trans
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1,h2]
  · rw [abs_zero]
    positivity

theorem picked_window (S : Registry) (u k : ℕ) (hk : k ≤ 41) :
    |moment (oneCut (pick S u)) k / ((pick S u).cost : ℝ)| ≤
      22000 * (49/30 : ℝ)^k := by
  let r := pick S u
  have hc : (1 : ℝ) ≤ r.cost := by exact_mod_cast r.positive
  have hp : (0 : ℝ) < r.cost := lt_of_lt_of_le zero_lt_one hc
  have hk' : (k : ℝ) ≤ 41 := by exact_mod_cast hk
  have hscale : 13 * (k : ℝ)^2 + 4 ≤ 22000 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2]
  change |moment (oneCut r) k / (r.cost : ℝ)| ≤ _
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  change |13 * (∑ n ∈ Icc 2 (2^k), part r k n) - (if r.pole then correction k else 0)| ≤
    22000 * (49/30 : ℝ)^k * (r.cost : ℝ)
  apply (cut_abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13)]
  have pole := (pole_bound r.pole k).trans (le_mul_of_one_le_right (by positivity) hc)
  calc
    _ ≤ 13 * ((49/30 : ℝ)^k * ((r.cost : ℝ) * (k : ℝ)^2)) +
        4 * (49/30 : ℝ)^k * (r.cost : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (picked_sum S u k) (by norm_num)) pole
    _ = (13 * (k : ℝ)^2 + 4) * (49/30 : ℝ)^k * (r.cost : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (by positivity)) hp.le

end CutConstruction
end
