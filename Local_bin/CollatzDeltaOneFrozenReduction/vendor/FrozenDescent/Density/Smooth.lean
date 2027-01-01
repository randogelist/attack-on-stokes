/- Adapted from Level.Descent.Density.Smooth by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Energy
public import FrozenDescent.Density.Projection

/-! The absolute-mean price for moving the terminal precision. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzPosDens CollatzLocal.Five

variable {m n D : ℕ}

private theorem avg_cm (D : ℕ) (c : ℝ) (g : ResidueGroup D → ℝ) :
    residueAvg D (fun y => c * g y) = c * residueAvg D g := by
  rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]

private theorem rms {g : ResidueGroup D → ℝ} {B : ℝ} (hb : 0 < B)
    (he : residueAvg D (fun y => g y ^ 2) ≤ B ^ 2) :
    residueAvg D (fun y => |g y|) ≤ B := by
  have hi : residueAvg D (fun y => 2 * B * |g y|) ≤
      residueAvg D (fun y => g y ^ 2 + B ^ 2) := by
    refine residueAvg_mono fun y => ?_
    have h := sq_nonneg (|g y| - B)
    rw [sub_sq, sq_abs] at h
    linarith
  rw [avg_cm D _ (fun y => |g y|), residueAvg_add, residueAvg_const] at hi
  apply le_of_mul_le_mul_left _ hb
  linarith

theorem mean_band {f : ResidueGroup D → ℝ} {B E : ℝ} (hb : 0 < B)
    (hh : BandBound m n f (B ^ 2) E) :
    residueAvg D (fun y => |detail m n f y|) ≤ B + E := by
  obtain ⟨g,_,_,hp,hr⟩ := hh
  have h1 := rms hb hp
  refine le_trans ?_ (add_le_add h1 hr)
  rw [← residueAvg_add]
  refine residueAvg_mono fun y => ?_
  have h := abs_add_le (g y) (detail m n f y - g y)
  rw [add_sub_cancel] at h
  exact h

theorem distance_bound (hn : 92000 ≤ n) (hm : m ≤ n) (hw : n ≤ m + 5000) :
    dist hm ≤ 94000 / (n : ℝ) ^ 2 := by
  have hn0 : 0 < n := by omega
  rcases hm.eq_or_lt with h|lt
  · subst m
    rw [dist_proj le_rfl le_rfl]
    simp only [avgDist, sub_self, abs_zero, residueAvg_const]
    positivity
  have hs := mean_band (by positivity) (thin_band hn lt hw)
  apply (dist_triangle lt.le hn0).trans
  refine le_trans (add_le_add_right hs _) ?_
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end CollatzLocal.Descent
end
