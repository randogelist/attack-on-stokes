import FourierTable
import FourierRows

/-! Piecewise linear interpolation. The clamping in both the integer and
real domains enforces the range by construction. The transcript supplied
by FourierData.py lies inside the clamp, including both endpoints. -/
noncomputable section
namespace Peng.Fourier

def knot (n : ℕ) : ℝ :=
  (↑(max 400000000000 (min 1100000000000 (ordinate n))) : ℝ) / 1000000000000

theorem knot_range (n : ℕ) : 2/5 ≤ knot n ∧ knot n ≤ 11/10 := by
  have ha : 400000000000 ≤ max 400000000000 (min 1100000000000 (ordinate n)) := le_max_left _ _
  have hb : max 400000000000 (min 1100000000000 (ordinate n)) ≤ 1100000000000 :=
    max_le (by norm_num) (min_le_left _ _)
  have hc : (400000000000:ℝ) ≤ ↑(max 400000000000 (min 1100000000000 (ordinate n))) :=
    by exact_mod_cast ha
  have hd : (↑(max 400000000000 (min 1100000000000 (ordinate n))) : ℝ) ≤ 1100000000000 :=
    by exact_mod_cast hb
  unfold knot
  constructor <;> linarith

def lerp (base : ℕ) (u : ℝ) : ℝ :=
  let n := ⌊u⌋₊
  let t := max (0:ℝ) (min 1 (u - n))
  (1-t) * knot (base+n) + t * knot (base+n+1)

theorem lerp_range (base : ℕ) (u : ℝ) : 2/5 ≤ lerp base u ∧ lerp base u ≤ 11/10 := by
  let n := ⌊u⌋₊
  let t := max (0:ℝ) (min 1 (u - n))
  have hl : 0 ≤ t := le_max_left _ _
  have hr : 0 ≤ 1 - t := sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
  obtain ⟨hl₁,hu₁⟩ := knot_range (base+n)
  obtain ⟨hl₂,hu₂⟩ := knot_range (base+n+1)
  change 2/5 ≤ (1-t) * knot (base+n) + t * knot (base+n+1) ∧
    (1-t) * knot (base+n) + t * knot (base+n+1) ≤ 11/10
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl₁ hr, mul_le_mul_of_nonneg_left hl₂ hl]
  · linarith only [mul_le_mul_of_nonneg_left hu₁ hr, mul_le_mul_of_nonneg_left hu₂ hl]

def interp (r : ℝ) : ℝ :=
  if r < 2 then lerp 0 (1200*(r-1))
  else if r < 4 then lerp 1200 (400*(r-2))
  else if r < 9 then lerp 2000 (200*(r-4))
  else if r < 27 then lerp 3000 (100*(r-9))
  else if r < 55 then lerp 4800 (50*(r-27))
  else if r < 108 then lerp 6200 (25*(r-55))
  else if r < 180 then lerp 7525 (5*(r-108))
  else if r < 5000 then lerp 7885 (r-180)
  else 1

theorem interp_range (r : ℝ) : 2/5 ≤ interp r ∧ interp r ≤ 11/10 := by
  unfold interp
  repeat' split
  all_goals first | exact lerp_range _ _ | norm_num

theorem interp_valid (r : ℝ) (_hr : 1 < r) : 0 ≤ interp r ∧ interp r < 2 := by
  obtain ⟨h₁,h₂⟩ := interp_range r
  constructor <;> linarith

theorem interp_tail {r : ℝ} (hr : 5000 ≤ r) : interp r = 1 := by
  unfold interp
  repeat' split
  all_goals first | rfl | linarith

theorem interp_two : interp 2 = 726058455421/1000000000000 := by
  have l0 : lerp 1200 0 = knot 1200 := by norm_num [lerp]
  norm_num [interp,l0]
  norm_num [knot,ordinate_at_two]

theorem diagonal_checked : demandSq 1 ≤ 8*(2-interp 2)*(1-F rows 0 0-406/1000) := by
  rw [interp_two,rows_total]
  norm_num [demandSq,scale]

end Peng.Fourier
