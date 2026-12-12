import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxMul

noncomputable section
namespace BKQ

theorem DBox.zero_covers : DBox.zero.Covers 0 := by
  simp [DBox.Covers, DBox.val, DBox.zero]

theorem DBox.one_covers : DBox.one.Covers 1 := by
  simp [DBox.Covers, DBox.val, DBox.one]

theorem DBox.int_covers (a : ℤ) : (DBox.rat a 0 1).Covers (a : ℂ) := by
  simpa only [Int.cast_one, div_one] using DBox.real_covers a 1 (by decide)

theorem DBox.Covers.add {u v : DBox} {z w : ℂ} (hu : u.Covers z) (hv : v.Covers w) :
    (u.add v).Covers (z + w) := by
  have he : (boxScale : ℂ) * (z + w) - (u.add v).val =
      ((boxScale : ℂ) * z - u.val) + ((boxScale : ℂ) * w - v.val) := by
    simp only [DBox.add, DBox.val, Int.cast_add]
    ring
  unfold DBox.Covers at *
  rw [he]
  change _ ≤ ((u.r + v.r : ℤ) : ℝ)
  rw [Int.cast_add]
  exact (norm_add_le _ _).trans (add_le_add hu hv)

theorem DBox.Covers.neg {u : DBox} {z : ℂ} (hu : u.Covers z) : u.neg.Covers (-z) := by
  have he : (boxScale : ℂ) * (-z) - u.neg.val = -((boxScale : ℂ) * z - u.val) := by
    simp only [DBox.neg, DBox.val, Int.cast_neg]
    ring
  unfold DBox.Covers
  rw [he, norm_neg]
  exact hu

theorem DBox.Covers.pow {u : DBox} {z : ℂ} (hu : u.Covers z) (n : ℕ) :
    (u.pow n).Covers (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact DBox.one_covers
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem DBox.sum_covers (f : ℕ → DBox) (g : ℕ → ℂ) (n : ℕ)
    (h : ∀ i < n, (f i).Covers (g i)) :
    (DBox.sum f n).Covers (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact DBox.zero_covers
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem DBox.Covers.bound {u : DBox} {z : ℂ} (hu : u.Covers z)
    (hs : u.small = true) : ‖z‖ ≤ 1 / 2000000 := by
  unfold DBox.Covers at hu
  unfold DBox.small at hs
  have he : (u.size + u.r) * 2000000 ≤ boxScale := of_decide_eq_true hs
  have hr : ((u.size : ℝ) + (u.r : ℝ)) * 2000000 ≤ (boxScale : ℝ) := by
    exact_mod_cast he
  have hp : (0 : ℝ) < (boxScale : ℝ) := by exact_mod_cast boxScale_pos
  have ht := norm_add_le ((boxScale : ℂ) * z - u.val) u.val
  rw [sub_add_cancel, norm_mul, Complex.norm_intCast, abs_of_pos hp] at ht
  have hv := ht.trans (add_le_add hu (DBox.size_bound u))
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hv, hr]

end BKQ
end
