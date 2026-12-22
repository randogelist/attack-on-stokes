import URHStrong.Spine.Rounding

/-!
Symmetrize the grid in the same normalization as F. On the full
quadratic form the entrywise rounding error costs at most 2/11 of the
diagonal regularizer.
-/

set_option autoImplicit false
noncomputable section

namespace URHStrong.Moments
open Finset
open URHConditional (Code word sample grid)

variable {m : ℕ}

private def piece (c : Code) (v : Fin m → ℚ) (i j : Fin m) : ℝ :=
  ((v i : ℝ) * (v j : ℝ) / (11 + (i.val : ℝ) + (j.val : ℝ))) *
    (sample c m i.val : ℝ)

private theorem grid_term (c : Code) (v : Fin m → ℚ) (i j : Fin m) :
    (v i : ℝ) * (grid c m i.val j.val : ℝ) * (v j : ℝ) =
      piece c v i j + piece c v j i +
        (if i = j then (v i : ℝ)^2 / (m : ℝ)^2 else 0) := by
  by_cases e : i = j
  · subst j
    unfold piece grid
    rw [if_pos (rfl : i.val = i.val), if_pos (rfl : i = i)]
    push_cast
    simp only [div_eq_mul_inv, inv_pow]
    ring
  · have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
    unfold piece grid
    rw [if_neg ne, if_neg e]
    push_cast
    rw [show (11 : ℝ) + (j.val : ℝ) + (i.val : ℝ) =
        (11 : ℝ) + (i.val : ℝ) + (j.val : ℝ) by ring]
    ring

theorem F_symmetrization (c : Code) (v : Fin m → ℚ) :
    (pairing c m v v : ℝ) = 2 * F v (fun i => (sample c m i : ℝ)) +
      V v ^ 2 / (m : ℝ)^2 := by
  have hd : (∑ i : Fin m, ∑ j : Fin m,
      if i = j then (v i : ℝ)^2 / (m : ℝ)^2 else 0) = V v ^ 2 / (m : ℝ)^2 := by
    rw [V_sq]
    unfold energy
    simp [Finset.sum_div]
  have hs : (∑ i : Fin m, ∑ j : Fin m, piece c v j i) =
      ∑ i : Fin m, ∑ j : Fin m, piece c v i j := Finset.sum_comm
  unfold pairing
  simp only [Rat.cast_sum, Rat.cast_mul, grid_term, Finset.sum_add_distrib]
  rw [hd, hs]
  simp only [F, piece, two_mul]

private theorem abs_l1_sq (v : Fin m → ℚ) :
    (∑ i : Fin m, |(v i : ℝ)|)^2 ≤ (m : ℝ) * V v ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin m => (1 : ℝ)) (fun i => |(v i : ℝ)|)
  rw [V_sq]
  unfold energy
  simpa [sq_abs] using h

private theorem F_defect (v : Fin m → ℚ) (hm : 0 < (m : ℝ))
    (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 1 / (m : ℝ)^3) :
    |F v a| ≤ V v ^ 2 / (11 * (m : ℝ)^2) := by
  let C := 1 / (11 * (m : ℝ)^3)
  have hc : 0 ≤ C := by unfold C; positivity
  have term (i j : Fin m) :
      |((v i : ℝ) * (v j : ℝ) / (11 + (i.val : ℝ) + (j.val : ℝ))) * a i.val| ≤
        |(v i : ℝ)| * |(v j : ℝ)| * C := by
    have hden : (11 : ℝ) ≤ 11 + (i.val : ℝ) + (j.val : ℝ) := by
      exact (le_add_of_nonneg_right (show (0 : ℝ) ≤ i.val by positivity)).trans
        (le_add_of_nonneg_right (show (0 : ℝ) ≤ j.val by positivity))
    have hpos : (0 : ℝ) < 11 := by norm_num
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (hpos.trans_le hden)]
    calc
      _ ≤ (|(v i : ℝ)| * |(v j : ℝ)| / 11) * (1 / (m : ℝ)^3) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) hpos hden)
          (ha i.val) (abs_nonneg _) (by positivity)
      _ = _ := by unfold C; field_simp <;> ring
  calc
    |F v a| ≤ ∑ i : Fin m, ∑ j : Fin m, |(v i : ℝ)| * |(v j : ℝ)| * C := by
      unfold F
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => term i j)
    _ = (∑ i : Fin m, |(v i : ℝ)|)^2 * C := by
      rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
    _ ≤ (m : ℝ) * V v ^ 2 * C := mul_le_mul_of_nonneg_right (abs_l1_sq v) hc
    _ = _ := by unfold C; field_simp <;> ring

theorem margin_of_raw {m : ℕ} (c : URHConditional.Code) (v : Fin m → ℚ)
    (hm : 2 ≤ m)
    (h : -(V v ^ 2 / (8 * (m : ℝ)^2)) ≤ F v (raw c m)) : Margin c m v := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let a := fun i => (sample c m i : ℝ)
  have he := F_defect v hp (fun i => a i - raw c m i) (fun i => sample_error c m i hm)
  rw [F_sub v a (raw c m)] at he
  have hlo := (abs_le.mp he).1
  have hdiv (r : ℝ) (hr : 0 < r) :
      V v ^ 2 / (r * (m : ℝ)^2) = (V v ^ 2 / (m : ℝ)^2) / r := by
    field_simp <;> ring
  have hn : 0 ≤ V v ^ 2 / (m : ℝ)^2 := by positivity
  rw [hdiv 11 (by norm_num)] at hlo
  rw [hdiv 8 (by norm_num)] at h
  unfold Margin
  refine (Rat.cast_le (K := ℝ)).mp ?_
  push_cast
  rw [← V_sq v, F_symmetrization, hdiv 2 (by norm_num)]
  change (V v ^ 2 / (m : ℝ)^2) / 2 ≤ 2 * F v a + V v ^ 2 / (m : ℝ)^2
  linarith only [hn, hlo, h]

theorem margin_one (c : URHConditional.Code) (v : Fin 1 → ℚ) : Margin c 1 v := by
  have hh : 0 ≤ URHConditional.harmonic (6+0) := by
    unfold URHConditional.harmonic
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hei : Finset.Icc 2 (1 : ℕ) = ∅ := by
    ext n
    simp [Finset.mem_Icc] <;> omega
  have hs : 0 ≤ sample c 1 0 := by
    unfold sample word
    rw [hei, sum_empty, sub_zero]
    refine div_nonneg ?_ (by positivity)
    apply Int.cast_nonneg
    exact add_nonneg (Int.floor_nonneg.mpr (mul_nonneg (by positivity) hh))
      (Int.floor_nonneg.mpr (by positivity))
  have hd : 1 ≤ grid c 1 0 0 := by
    unfold grid
    rw [if_pos rfl, Nat.cast_one, inv_one, one_pow]
    exact le_add_of_nonneg_left (div_nonneg (add_nonneg hs hs) (by positivity))
  unfold Margin energy pairing
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_one, one_pow, mul_one]
  nlinarith only [sq_nonneg (v 0), mul_le_mul_of_nonneg_right hd (sq_nonneg (v 0))]

end URHStrong.Moments
end
