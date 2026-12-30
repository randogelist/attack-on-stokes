import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Scale

/-!
Lengths in the retained outer window. Rounding the radius up and
the intermediate rank down preserves the cardinality allowance and
the lower length bound used for the outer residue count.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

def radius (r : ℕ) := ⌈120 * Real.sqrt (Real.log r * r)⌉₊

def lengths (r : ℕ) :=
  Finset.Ioc (2*(805*r/1000 - radius r)) (2*(805*r/1000 + radius r))

private theorem radius_round (r : ℕ) :
    (radius r : ℝ) < 120 * Real.sqrt (Real.log r * r) + 1 := by
  unfold radius
  exact Nat.ceil_lt_add_one (by positivity)

private theorem exp_start : (10000000000:ℝ)*27 ≤ Real.exp 27 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
    (show (27/10:ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 27
  rw [← Real.exp_nat_mul] at h
  simp only [Nat.cast_ofNat,mul_one] at h
  exact (show (10000000000:ℝ)*27 ≤ (27/10:ℝ)^27 by norm_num).trans h

private theorem window_growth {r : ℕ} (hr : Real.exp shifted ≤ (r:ℝ)) :
    27 ≤ Real.log r ∧ 10000000000 * Real.log r ≤ (r:ℝ) := by
  have hr₀ := (Real.exp_pos _).trans_le hr
  have hx : 27 ≤ Real.log r := by
    have hh := (Real.le_log_iff_exp_le hr₀).mpr hr
    unfold shifted at hh
    linarith only [Reserve.x₀_bounds.1,hh]
  refine ⟨hx,?_⟩
  have hl : Real.log r ≤ 27 * Real.exp (Real.log r - 27) := by
    linarith only [hx,Real.add_one_le_exp (Real.log r - 27)]
  calc
    _ ≤ 10000000000 * (27 * Real.exp (Real.log r - 27)) :=
      mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = (10000000000 * 27) * Real.exp (Real.log r - 27) := (mul_assoc _ _ _).symm
    _ ≤ Real.exp 27 * Real.exp (Real.log r - 27) :=
      mul_le_mul_of_nonneg_right exp_start (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, show 27 + (Real.log r - 27) = Real.log r by ring,
        Real.exp_log hr₀]

theorem window_card {r : ℕ} (hr : Real.exp shifted ≤ (r:ℝ)) :
    ((lengths r).card:ℝ) ≤ 490 * Real.sqrt (Real.log r) * Real.exp (Real.log r/2) := by
  have hr₀ := (Real.exp_pos _).trans_le hr
  obtain ⟨hx,hg⟩ := window_growth hr
  have hx₀ : 0 ≤ Real.log r := by linarith only [hx]
  have h₁ : 1 ≤ Real.log r * (r:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hx hr₀.le
    linarith only [h,hx,hg]
  have hs : 1 ≤ Real.sqrt (Real.log r * r) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h₁
  have he : Real.sqrt r = Real.exp (Real.log r/2) := by
    calc
      _ = Real.sqrt (Real.exp (Real.log r/2)^2) := by
        rw [sq,← Real.exp_add,show Real.log r/2 + Real.log r/2 = Real.log r by ring,
          Real.exp_log hr₀]
      _ = _ := Real.sqrt_sq (Real.exp_pos _).le
  have hn : (lengths r).card ≤ 4 * radius r := by
    rw [lengths,Nat.card_Ioc]
    omega
  have hn' : ((lengths r).card:ℝ) ≤ 4 * (radius r : ℝ) := by exact_mod_cast hn
  rw [← he,mul_assoc,← Real.sqrt_mul hx₀]
  linarith only [hn',radius_round r,hs]

theorem window_lower {r ℓ : ℕ} (hr : Real.exp shifted ≤ (r:ℝ)) (hl : ℓ ∈ lengths r) :
    321*r ≤ 200*ℓ := by
  obtain ⟨hx,hg⟩ := window_growth hr
  have hbig : 100000 ≤ r := by
    exact_mod_cast (show (100000:ℝ) ≤ (r:ℝ) by linarith only [hx,hg])
  have hs : Real.sqrt (Real.log r * r) ≤ (r:ℝ) / 100000 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hw : 500 * radius r ≤ r := by
    exact_mod_cast (show 500 * (radius r:ℝ) ≤ (r:ℝ) by
      linarith only [hx,hg,hs,radius_round r])
  unfold lengths at hl
  have hlo := (Finset.mem_Ioc.mp hl).1
  omega

#print axioms window_card
#print axioms window_lower
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
