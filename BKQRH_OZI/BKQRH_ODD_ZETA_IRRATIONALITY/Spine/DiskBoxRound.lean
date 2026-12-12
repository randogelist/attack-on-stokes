import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBox

/-!
# Rounding rational coordinates to the integer grid

For a positive denominator, Euclidean division rounds down even when the
numerator is negative. The errors in the two coordinates cost at most
two units of the grid in complex norm.
-/

noncomputable section
namespace BKQ

theorem boxScale_pos : (0 : ℤ) < boxScale := by
  unfold boxScale
  positivity

private theorem boxDiv_error (a d : ℤ) (hd : 0 < d) :
    |(a : ℝ) / (d : ℝ) - ((a / d : ℤ) : ℝ)| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (0 : ℝ) ≤ ((a % d : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg a hd.ne'
  have h1 : ((a % d : ℤ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Int.emod_lt_of_pos a hd).le
  have he : (d : ℝ) * ((a / d : ℤ) : ℝ) + ((a % d : ℤ) : ℝ) = (a : ℝ) := by
    simpa only [Int.cast_add, Int.cast_mul] using
      congrArg (fun m : ℤ => (m : ℝ)) (Int.mul_ediv_add_emod a d)
  have herr : (a : ℝ) / (d : ℝ) - ((a / d : ℤ) : ℝ) =
      ((a % d : ℤ) : ℝ) / (d : ℝ) := by
    apply (eq_div_iff hd'.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hd'.ne', mul_comm ((a / d : ℤ) : ℝ)]
    linarith only [he]
  rw [herr, abs_of_nonneg (div_nonneg h0 hd'.le), div_le_iff₀ hd', one_mul]
  exact h1

theorem boxDiv_bound (a d : ℤ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((a / d : ℤ) : ℝ) + 1 := by
  linarith only [(abs_le.mp (boxDiv_error a d hd)).2]

theorem boxRound (a b d : ℤ) (hd : 0 < d) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I) / (d : ℂ) -
      (((a / d : ℤ) : ℂ) + ((b / d : ℤ) : ℂ) * Complex.I)‖ ≤ 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_intCast_re, Complex.div_intCast_im,
    Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.intCast_re, Complex.intCast_im, neg_zero, add_zero, zero_add]
  exact (add_le_add (boxDiv_error a d hd) (boxDiv_error b d hd)).trans (by norm_num)

theorem DBox.rat_covers (a b d : ℤ) (hd : 0 < d) :
    (DBox.rat a b d).Covers (((a : ℂ) + (b : ℂ) * Complex.I) / (d : ℂ)) := by
  have he : (boxScale : ℂ) * (((a : ℂ) + (b : ℂ) * Complex.I) / (d : ℂ)) =
      (((a * boxScale : ℤ) : ℂ) + ((b * boxScale : ℤ) : ℂ) * Complex.I) / (d : ℂ) := by
    push_cast
    ring
  unfold DBox.Covers
  rw [he]
  simpa only [DBox.rat, DBox.val, show ((2 : ℤ) : ℝ) = 2 by norm_num] using
    boxRound (a * boxScale) (b * boxScale) d hd

theorem DBox.real_covers (a d : ℤ) (hd : 0 < d) :
    (DBox.rat a 0 d).Covers ((a : ℂ) / (d : ℂ)) := by
  simpa only [Int.cast_zero, zero_mul, add_zero] using DBox.rat_covers a 0 d hd

theorem DBox.size_bound (u : DBox) : ‖u.val‖ ≤ (u.size : ℝ) := by
  unfold DBox.val DBox.size
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
    Int.cast_add, Int.cast_abs, le_refl]

end BKQ
end
