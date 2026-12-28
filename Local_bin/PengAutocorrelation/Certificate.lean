import Reassembly
import Ordinates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
The four rational windows and all knot values from the accepted Arb input.
No floating point values enter the mathematical statements.
-/
noncomputable section
namespace Peng.Cert
open Finset Real MeasureTheory

def ell := Real.log 2

lemma ell_pos : 0 < ell := Real.log_pos (by norm_num)

lemma ell_window : 69/100 < ell ∧ ell < 7/10 := by
  unfold ell
  constructor
  · linarith only [Real.log_two_gt_d9]
  · linarith only [Real.log_two_lt_d9]

structure Row where
  p : ℝ
  R : ℝ
  alpha : ℝ
  s : ℝ
  z : ℝ
  u : ℝ
  t : ℝ

def row1 : Row := ⟨(192353113 / 1000000000), (22909491433 / 1000000000), (155116247561 / 500000000), (1112457 / 1953125), (1637997 / 1250000), (-783186017 / 500000000), (-257538089 / 250000000)⟩

def row2 : Row := ⟨(101894867 / 500000000), (13629345671 / 250000000), (384203101903 / 250000000), (585405601 / 1000000000), (666098841 / 500000000), (-313085321 / 200000000), (-509256459 / 500000000)⟩

def row3 : Row := ⟨(30452073 / 250000000), (78756449 / 781250), (3371097472013 / 1000000000), (428216431 / 1000000000), (557547077 / 500000000), (-62669787 / 40000000), (-1146870061 / 1000000000)⟩

def row4 : Row := ⟨(26427131 / 200000000), (600050369 / 4000000), (5534418498069 / 1000000000), (152770121 / 500000000), (7361967 / 8000000), (-1567252033 / 1000000000), (-86726027 / 62500000)⟩

def Row.Regular (w : Row) : Prop :=
  0 < w.p ∧ 2 ≤ w.R ∧ w.R ≤ 160 ∧ 1 < w.alpha ∧ w.alpha ≤ 75^2 ∧
  0 < w.s ∧ w.s ≤ 1 ∧ 0 < w.z ∧ -2 ≤ w.t ∧ w.t ≤ 2

theorem regular1 : row1.Regular := by norm_num [row1, Row.Regular]
theorem regular2 : row2.Regular := by norm_num [row2, Row.Regular]
theorem regular3 : row3.Regular := by norm_num [row3, Row.Regular]
theorem regular4 : row4.Regular := by norm_num [row4, Row.Regular]

def Row.weight (w : Row) (j : ℕ) := (max (w.alpha - (j:ℝ)^2) 0)^2

def Row.norm (w : Row) := ∑ j ∈ Icc 1 74, w.weight j

def Row.lam (w : Row) (j : ℕ) := w.weight j / w.norm

def Row.M (w : Row) := ∑ j ∈ Icc (1:ℕ) 74, (j:ℝ)^2 * w.lam j

/-- The conservative rational constant from the finite transport calculation.
This is slightly larger than 3 sqrt(3)/16. Both Arb programs in replay/
use exactly this value. -/
def gamma : ℝ := 324761 / 1000000

def Row.B (w : Row) : ℝ :=
  (gamma * (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j))^2) ^ (1 / 3 : ℝ)

lemma Row.weight_nn (w : Row) (j : ℕ) : 0 ≤ w.weight j := sq_nonneg _

lemma Row.norm_pos {w : Row} (hw : w.Regular) : 0 < w.norm := by
  have ha := hw.2.2.2.1
  apply sum_pos' (fun j _ => w.weight_nn j)
  refine ⟨1, by simp, ?_⟩
  have hh : 0 < max (w.alpha - (↑(1:ℕ):ℝ)^2) 0 := by
    exact lt_of_lt_of_le (by push_cast; linarith) (le_max_left _ _)
  exact pow_pos hh _

lemma Row.lam_nonneg {w : Row} (hw : w.Regular) (j : ℕ) : 0 ≤ w.lam j :=
  div_nonneg (w.weight_nn _) (Row.norm_pos hw).le

lemma Row.lam_sum {w : Row} (hw : w.Regular) : ∑ j ∈ Icc 1 74, w.lam j = 1 := by
  unfold Row.lam
  rw [← sum_div]
  exact div_self (Row.norm_pos hw).ne'

lemma Row.lam_zero {w : Row} (hw : w.Regular) {j : ℕ} (hj : 75 ≤ j) :
    w.lam j = 0 := by
  have he : (75:ℝ)^2 ≤ (j:ℝ)^2 := by gcongr; exact_mod_cast hj
  have ht := hw.2.2.2.2.1
  simp [Row.lam, Row.weight, max_eq_right (sub_nonpos.mpr (ht.trans he))]

lemma Row.M_ge {w : Row} (hw : w.Regular) : 1 ≤ w.M := by
  rw [← Row.lam_sum hw]
  unfold Row.M
  refine sum_le_sum fun j hj => ?_
  apply le_mul_of_one_le_left (Row.lam_nonneg hw j)
  have h : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  exact one_le_pow₀ h

lemma Row.B_nn (w : Row) : 0 ≤ w.B := by
  unfold Row.B gamma
  positivity

lemma Row.B_cube (w : Row) :
    w.B^3 = gamma * (∑ j ∈ Icc 1 74, w.lam j * Real.sqrt (w.lam j))^2 := by
  unfold Row.B
  rw [← Real.rpow_mul_natCast (by unfold gamma; positivity)]
  norm_num

def G (s q : ℝ) : ℝ :=
  (∫ t in -(ell/2)..ell/2, Real.exp (-((q+t)^2/s^2))) / ell

lemma G_nn (s q : ℝ) : 0 ≤ G s q := by
  apply div_nonneg _ ell_pos.le
  exact intervalIntegral.integral_nonneg (by linarith [ell_pos]) fun _ _ => (Real.exp_pos _).le

def Row.D (w : Row) (r : ℝ) : ℝ :=
  max (1 - |Real.log r|/ell) 0 * Real.exp (w.u * Real.log r)

def Row.E (w : Row) (r : ℝ) : ℝ :=
  w.s * Real.sqrt (2*Real.pi/3) / ell *
    Real.exp (w.t * Real.log r - 3*(Real.log r)^2 / (8*w.s^2))

def Row.used (w : Row) (r : ℝ) : ℝ :=
  w.p * ((w.M-1)*G w.s (Real.log (r/w.R))/r + w.B/3*(w.z^2*w.D r + 2*w.E r/w.z))

def Row.bonus (w : Row) (r : ℝ) : ℝ :=
  w.p*w.M*G w.s (Real.log (scale r/w.R)) *
    Real.exp (-((Real.log (1+1/r))^2 / (4*w.s^2)))

lemma Row.bonus_nn {w : Row} (hw : w.Regular) (r : ℝ) : 0 ≤ w.bonus r :=
  mul_nonneg (mul_nonneg (mul_nonneg hw.1.le (le_trans zero_le_one (Row.M_ge hw)))
    (G_nn _ _)) (Real.exp_pos _).le

def m (r : ℝ) := 2 - 2*(row1.used r + row2.used r + row3.used r + row4.used r)
def W (r : ℝ) := row1.bonus r + row2.bonus r + row3.bonus r + row4.bonus r

lemma W_nn (r : ℝ) : 0 ≤ W r :=
  add_nonneg (add_nonneg (add_nonneg (Row.bonus_nn regular1 r) (Row.bonus_nn regular2 r))
    (Row.bonus_nn regular3 r)) (Row.bonus_nn regular4 r)

def address (r : ℝ) : ℝ :=
  if r < 2 then 1200*(r-1)
  else if r < 4 then 1200+400*(r-2)
  else if r < 9 then 2000+200*(r-4)
  else if r < 27 then 3000+100*(r-9)
  else if r < 55 then 4800+50*(r-27)
  else if r < 108 then 6200+25*(r-55)
  else if r < 180 then 7525+5*(r-108)
  else 7885+(r-180)

def plateau : ℝ := 4999 / 5000

lemma plateau_pos : 0 < plateau := by unfold plateau; norm_num

def interp (r : ℝ) : ℝ :=
  if 640 ≤ r then plateau else
    let a := address r
    let i := ⌊a⌋₊
    let t := min 1 (max 0 (a-i))
    ((1-t)*(Peng.Table.ordinate i:ℝ) + t*(Peng.Table.ordinate (i+1):ℝ)) / 10^12

lemma interp_nn (r : ℝ) : 0 ≤ interp r := by
  unfold interp
  split
  · exact plateau_pos.le
  · dsimp only
    exact div_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (Nat.cast_nonneg _))
      (mul_nonneg (le_min zero_le_one (le_max_left _ _)) (Nat.cast_nonneg _))) (by norm_num)

def h (r : ℝ) := if r ≤ 1 then m r else interp r

lemma h_tail {r : ℝ} (hr : 640 ≤ r) : h r = plateau := by
  simp [h, interp, if_neg (show ¬r ≤ 1 by linarith), hr]

lemma h_lower {r : ℝ} (hr : r ≤ 1) : h r = m r := if_pos hr

end Peng.Cert
