import Mathlib.Analysis.Real.Pi.Bounds
import QQRH_PartB.Spine.BudgetDefinition
import QQRH_PartB.Spine.GaussianDerivative

namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory Real
noncomputable section

/-- The uniform parameter ranges for the real-variable estimate. -/
structure BudgetParams (m h : ℕ) (b : Bool) (N a c : ℝ) : Prop where
  large : 1024 ≤ N
  tlo : 64 ≤ heatTime h
  thi : heatTime h ≤ N / 63
  ylo : N ≤ center m h b
  yhi : center m h b ≤ N + 1 / 8
  left : a = 2 * N / 3
  clo : 2 * N ≤ c
  chi : c ≤ 3 * N

namespace BudgetParams
variable {m h : ℕ} {b : Bool} {N a c : ℝ} (p : BudgetParams m h b N a c)
include p

theorem tpos : 0 < heatTime h := by linarith [p.tlo]
theorem npos : 0 < N := by linarith [p.large]
theorem apos : 0 < a := by linarith [p.left, p.large]
theorem ac : a ≤ c := by linarith [p.left, p.large, p.clo]

theorem slope_wide (v : ℝ) :
    |scoreSlope m h b v| ≤ (5 / 8) * wide (heatTime h) (center m h b) v := by
  let d := scoreDrift m h b v
  let k := heatTime h * d ^ 2 / 2
  have ht := p.tpos
  have hH : 0 ≤ scoreBell m h b v := by unfold scoreBell; positivity
  have hw : Real.exp k * scoreBell m h b v = wide (heatTime h) (center m h b) v := by
    have hex : k + -((v - center m h b) ^ 2) / (4 * heatTime h) =
        -(1 / (8 * heatTime h)) * (v - center m h b) ^ 2 := by
      unfold k d scoreDrift
      field_simp
      <;> ring
    unfold scoreBell wide
    rw [← mul_div_assoc, ← Real.exp_add, hex]
  have hk : 32 * d ^ 2 ≤ k := by
    unfold k
    linarith [mul_le_mul_of_nonneg_right p.tlo (sq_nonneg d)]
  have he := Real.add_one_le_exp k
  have hcoef : |1 / 2 + d| ≤ 5 / 8 * Real.exp k := by
    apply abs_le.mpr
    constructor
    · nlinarith only [hk, he, sq_nonneg (4*d+1), sq_nonneg d]
    · nlinarith only [hk, he, sq_nonneg (4*d-1), sq_nonneg d]
  unfold scoreSlope
  rw [abs_mul, abs_neg, abs_of_nonneg hH, ← hw, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef hH

theorem tilt_wide (v : ℝ) :
    Real.exp (v / 2) * wide (heatTime h) (center m h b) v =
      Real.exp (center m h b / 2 + heatTime h / 2) *
        wide (heatTime h) (center m h b + 2 * heatTime h) v := by
  have ht := p.tpos
  have he : v / 2 + -(1 / (8 * heatTime h)) * (v - center m h b) ^ 2 =
      center m h b / 2 + heatTime h / 2 +
        -(1 / (8 * heatTime h)) * (v - (center m h b + 2 * heatTime h)) ^ 2 := by
    field_simp
    <;> ring
  unfold wide
  rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, he]

theorem tilt_cut :
    Real.exp (center m h b / 2 + heatTime h / 2) / Real.exp a ≤ Real.exp (-(N / 8)) := by
  rw [← Real.exp_sub, Real.exp_le_exp]
  linarith [p.yhi, p.thi, p.left, p.large]

private theorem separation {v s : ℝ} (hv : v ≤ a ∨ c ≤ v)
    (hs : 0 ≤ s) (hs' : s ≤ 2 * heatTime h) :
    7 * N / 8 ≤ (v - (center m h b + s)) ^ 2 / (8 * heatTime h) := by
  have ht := p.tpos
  have hn := p.npos
  have hsep : (N / 3) ^ 2 ≤ (v - (center m h b + s)) ^ 2 := by
    rcases hv with hl | hr
    · have h : N / 3 ≤ center m h b + s - v := by linarith [p.ylo, p.left]
      have h' := pow_le_pow_left₀ (by linarith : 0 ≤ N / 3) h 2
      linarith only [h']
    · have h : N / 3 ≤ v - (center m h b + s) := by
        linarith [p.yhi, p.thi, p.large, p.clo]
      exact pow_le_pow_left₀ (by linarith) h 2
  apply (le_div_iff₀ (by positivity : 0 < 8 * heatTime h)).mpr
  linarith only [hsep, mul_le_mul_of_nonneg_left p.thi hn.le]

theorem wide_le_one (z v : ℝ) : wide (heatTime h) z v ≤ 1 := by
  have ht := p.tpos
  have hden : 1 ≤ Real.sqrt (4 * Real.pi * heatTime h) := by
    have h : 1 ≤ 4 * Real.pi * heatTime h :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (by linarith [p.tlo])
    simpa using Real.sqrt_le_sqrt h
  unfold wide
  rw [div_le_iff₀ (by positivity), one_mul]
  exact le_trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (sq_nonneg _))) hden

theorem wide_tail {v : ℝ} (hv : v ≤ a ∨ c ≤ v) :
    Real.exp (v / 2) * wide (heatTime h) (center m h b) v ≤ Real.exp (-(N / 8)) := by
  have ht := p.tpos
  have hsep := p.separation hv (s := 2 * heatTime h) (by positivity) le_rfl
  have hb : center m h b / 2 + heatTime h / 2 +
      -(1 / (8 * heatTime h)) * (v - (center m h b + 2 * heatTime h)) ^ 2 ≤ -(N / 8) := by
    rw [show -(1 / (8 * heatTime h)) * (v - (center m h b + 2 * heatTime h)) ^ 2 =
        -((v - (center m h b + 2 * heatTime h)) ^ 2 / (8 * heatTime h)) by ring]
    linarith only [hsep, p.large, p.yhi, p.thi]
  have hden : 1 ≤ Real.sqrt (4 * Real.pi * heatTime h) := by
    have h : 1 ≤ 4 * Real.pi * heatTime h :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (by linarith [p.tlo])
    simpa using Real.sqrt_le_sqrt h
  rw [p.tilt_wide v]
  unfold wide
  rw [← mul_div_assoc, ← Real.exp_add]
  exact (div_le_self (Real.exp_pos _).le hden).trans (Real.exp_le_exp.mpr hb)

theorem bell_tail {v : ℝ} (hv : v ≤ a ∨ c ≤ v) :
    Real.exp (v / 2) * scoreBell m h b v ≤
      Real.exp (-(N / 8)) * wide (heatTime h) (center m h b + heatTime h) v := by
  have ht := p.tpos
  have hsep := p.separation hv ht.le (by linarith)
  have he : v / 2 + -((v - center m h b) ^ 2) / (4 * heatTime h) =
      center m h b / 2 + heatTime h / 4 -
        2 * ((v - (center m h b + heatTime h)) ^ 2 / (8 * heatTime h)) := by
    field_simp
    <;> ring
  have hh : -(1 / (8 * heatTime h)) * (v - (center m h b + heatTime h)) ^ 2 =
      -((v - (center m h b + heatTime h)) ^ 2 / (8 * heatTime h)) := by ring
  unfold scoreBell wide
  rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, he, hh]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_exp]
  linarith only [hsep, p.large, p.yhi, p.thi]

theorem boundary_tail {v : ℝ} (hv : v ≤ a ∨ c ≤ v) :
    |gaussWeight m h b (Real.exp v) * Real.exp v| ≤ Real.exp (-(N / 8)) := by
  have he : gaussWeight m h b (Real.exp v) * Real.exp v =
      Real.exp (v / 2) * scoreBell m h b v := by
    rw [gaussWeight_exp, mul_right_comm, ← Real.exp_add,
      show -(v / 2) + v = v / 2 by ring]
  have hH : 0 ≤ scoreBell m h b v := by unfold scoreBell; positivity
  rw [he, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hH)]
  exact (p.bell_tail hv).trans (mul_le_of_le_one_right (Real.exp_pos _).le (p.wide_le_one _ _))

end BudgetParams

end
end QQRHPrimeRootArithmetic.PartB
