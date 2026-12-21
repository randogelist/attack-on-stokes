import QQRH_PartB.Spine.BudgetDefinition
import QQRH_PartB.Spine.GaussianDerivative

namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory
noncomputable section

section
open Real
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

/-! The derivative integral below the cutoff and the endpoint at the upper cutoff. -/
private theorem budget_log4 : 0 ≤ Real.log 4 ∧ Real.log 4 ≤ 2 := by
  refine ⟨Real.log_nonneg (by norm_num), ?_⟩
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The extra factor from the change of variables cancels the inverse
    exponential in the derivative. The remaining tilt is exp(v/2). -/
private theorem budget_low_change (m h : ℕ) (b : Bool) (a : ℝ) :
    (∫ x in (1 : ℝ)..Real.exp a, |deriv (gaussWeight m h b) x| * (Real.log 4 * x)) =
      ∫ v in (0 : ℝ)..a, Real.log 4 * (Real.exp (v / 2) * |scoreSlope m h b v|) := by
  let g : ℝ → ℝ := fun x => |deriv (gaussWeight m h b) x| * (Real.log 4 * x)
  have hc : ContinuousOn g (Real.exp '' Set.uIcc (0 : ℝ) a) := by
    have hd : ContinuousOn (deriv (gaussWeight m h b)) (Real.exp '' Set.uIcc (0 : ℝ) a) := by
      refine (gaussWeight_deriv_continuous m h b).mono ?_
      rintro _ ⟨v, _, rfl⟩
      exact Real.exp_pos v
    exact hd.abs.mul (continuousOn_const.mul continuousOn_id)
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [Real.exp_zero] at he
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro v _
  have hd := congrArg (fun z : ℝ => |z|) (gaussWeight_deriv_exp m h b v)
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)] at hd
  have ht : Real.exp (-(v / 2)) * Real.exp v = Real.exp (v / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change |deriv (gaussWeight m h b) (Real.exp v)| * (Real.log 4 * Real.exp v) *
      Real.exp v = Real.log 4 * (Real.exp (v / 2) * |scoreSlope m h b v|)
  calc
    _ = Real.log 4 * ((Real.exp v * |deriv (gaussWeight m h b) (Real.exp v)|) *
        Real.exp v) := by ring
    _ = _ := by rw [hd, ← ht]; ring

theorem budget_low {m h : ℕ} {b : Bool} {N a c : ℝ} (p : BudgetParams m h b N a c) :
    (∫ x in (1 : ℝ)..Real.exp a, |deriv (gaussWeight m h b) x| * (Real.log 4 * x)) ≤
      2 * N * Real.exp (-(N / 8)) := by
  rw [budget_low_change]
  let F : ℝ → ℝ := fun v => Real.log 4 * (Real.exp (v / 2) * |scoreSlope m h b v|)
  have hi : ‖∫ v in (0 : ℝ)..a, F v‖ ≤ 2 * Real.exp (-(N / 8)) * |a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro v hv
    rw [Set.uIoc_of_le p.apos.le] at hv
    have hw := p.wide_tail (v := v) (Or.inl hv.2)
    have hs := mul_le_mul_of_nonneg_left (p.slope_wide v) (Real.exp_pos (v / 2)).le
    rw [mul_left_comm (Real.exp (v / 2)) ((5 : ℝ) / 8)] at hs
    have hb : Real.exp (v / 2) * |scoreSlope m h b v| ≤ Real.exp (-(N / 8)) := by
      linarith only [hw, hs, Real.exp_pos (-(N / 8))]
    have hpos := mul_nonneg (Real.exp_pos (v / 2)).le (abs_nonneg (scoreSlope m h b v))
    have hF : 0 ≤ F v := mul_nonneg budget_log4.1 hpos
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    exact mul_le_mul budget_log4.2 hb hpos (by norm_num)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos p.apos] at hi
  have ha : a ≤ N := by linarith only [p.left, p.npos]
  calc
    _ ≤ 2 * Real.exp (-(N / 8)) * a := (le_abs_self _).trans hi
    _ ≤ 2 * Real.exp (-(N / 8)) * N := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

theorem budget_boundary {m h : ℕ} {b : Bool} {N a c : ℝ} (p : BudgetParams m h b N a c) :
    gaussWeight m h b (Real.exp c) * (Real.log 4 * Real.exp c) ≤
      2 * Real.exp (-(N / 8)) := by
  have hb := p.boundary_tail (v := c) (Or.inr le_rfl)
  calc
    _ = Real.log 4 * (gaussWeight m h b (Real.exp c) * Real.exp c) := by ring
    _ ≤ Real.log 4 * |gaussWeight m h b (Real.exp c) * Real.exp c| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) budget_log4.1
    _ ≤ _ := mul_le_mul budget_log4.2 hb (abs_nonneg _) (by norm_num)

/-! The derivative integral on the upper part of the Gaussian budget.
After the exponential substitution, the square-root term only needs
the unshifted wide bell. The term with the square of the logarithm
uses the wide bell translated by twice the heat time. -/
private def highIntegrand (m h : ℕ) (b : Bool) (A S a x : ℝ) : ℝ :=
  |deriv (gaussWeight m h b) x| * sourceMajorant A S (Real.exp a) x

private def highLogIntegrand (m h : ℕ) (b : Bool) (A S a v : ℝ) : ℝ :=
  |scoreSlope m h b v| *
    (A * ((v+a)^2 * Real.exp (v/2-a) + (v+S) * Real.exp (-(v/2))) + 2)

private theorem high_change_point (m h : ℕ) (b : Bool) (A S a v : ℝ) :
    (highIntegrand m h b A S a ∘ Real.exp) v * Real.exp v =
      highLogIntegrand m h b A S a v := by
  have hd := congrArg (fun z : ℝ => |z|) (gaussWeight_deriv_exp m h b v)
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)] at hd
  have hx : Real.exp (-(v/2)) * Real.exp v / Real.exp a = Real.exp (v/2-a) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hs : Real.exp (-(v/2)) * Real.sqrt (Real.exp v) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add,
      show -(v/2) + v * (1/2) = 0 by ring, Real.exp_zero]
  calc
    _ = |scoreSlope m h b v| *
        (Real.exp (-(v/2)) * sourceMajorant A S (Real.exp a) (Real.exp v)) := by
      simp only [Function.comp_apply, highIntegrand]
      rw [mul_right_comm, mul_comm |deriv (gaussWeight m h b) (Real.exp v)|, hd]
      ring
    _ = _ := by
      unfold highLogIntegrand sourceMajorant
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, ← hx]
      linear_combination 2 * |scoreSlope m h b v| * hs

private theorem high_change (m h : ℕ) (b : Bool) (A S a c : ℝ) :
    (∫ x in Real.exp a..Real.exp c, highIntegrand m h b A S a x) =
      ∫ v in a..c, highLogIntegrand m h b A S a v := by
  have hc : ContinuousOn (highIntegrand m h b A S a) (Real.exp '' Set.uIcc a c) := by
    have hc' : ContinuousOn (sourceMajorant A S (Real.exp a)) (Set.Ioi 0) := by
      intro x hx
      have hx' : 0 < x := hx
      apply ContinuousAt.continuousWithinAt
      unfold sourceMajorant
      fun_prop (disch := positivity)
    refine ((gaussWeight_deriv_continuous m h b).abs.mul hc').mono ?_
    rintro _ ⟨v, _, rfl⟩
    exact Real.exp_pos v
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [← he]
  simp_rw [high_change_point]

private theorem high_wide_integral {t a c : ℝ} (ht : 0 < t) (hac : a ≤ c) (y : ℝ) :
    (∫ v in a..c, wide t y v) ≤ 3 / 2 := by
  have hn : ∀ v, 0 ≤ wide t y v := by intro v; unfold wide; positivity
  obtain ⟨hw, hw'⟩ := wide_integral ht y
  rw [intervalIntegral.integral_of_le hac]
  calc
    _ ≤ ∫ v, wide t y v := setIntegral_le_integral hw (Filter.Eventually.of_forall hn)
    _ = Real.sqrt 2 := hw'
    _ ≤ _ := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem high_point {m h : ℕ} {b : Bool} {N a c A S v : ℝ}
    (p : BudgetParams m h b N a c) (hA : 0 < A) (hv : v ∈ Set.Icc a c) :
    highLogIntegrand m h b A S a v ≤
      (A * (16 * N^2) * Real.exp (-(N/8))) *
        wide (heatTime h) (center m h b + 2 * heatTime h) v +
      (A * (3 * N + |S|) * Real.exp (-(N/8)) + 5/4) *
        wide (heatTime h) (center m h b) v := by
  have ht := p.tpos
  have hN := p.npos
  have hw (y : ℝ) : 0 ≤ wide (heatTime h) y v := by unfold wide; positivity
  have hs := p.slope_wide v
  have hd : |scoreSlope m h b v| ≤ wide (heatTime h) (center m h b) v := by
    linarith only [hs, hw (center m h b)]
  have he₁ : |scoreSlope m h b v| * Real.exp (v/2-a) ≤
      Real.exp (-(N/8)) * wide (heatTime h) (center m h b + 2 * heatTime h) v := by
    calc
      _ ≤ wide (heatTime h) (center m h b) v * Real.exp (v/2-a) :=
        mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
      _ = Real.exp (v/2) * wide (heatTime h) (center m h b) v / Real.exp a := by
        rw [Real.exp_sub]
        ring
      _ = Real.exp (center m h b / 2 + heatTime h / 2) / Real.exp a *
          wide (heatTime h) (center m h b + 2 * heatTime h) v := by
        rw [p.tilt_wide v]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p.tilt_cut (hw _)
  have he₂ : |scoreSlope m h b v| * Real.exp (-(v/2)) ≤
      Real.exp (-(N/8)) * wide (heatTime h) (center m h b) v := by
    rw [mul_comm |scoreSlope m h b v|]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hv.1, p.left])) hd
      (abs_nonneg _) (Real.exp_pos _).le
  have hsq : (v+a)^2 ≤ 16 * N^2 := by
    have hu : v+a ≤ 4*N := by linarith [p.left, hv.2, p.chi]
    have hl : 0 ≤ v+a := by linarith [p.apos, hv.1]
    exact (pow_le_pow_left₀ hl hu 2).trans (le_of_eq (by ring))
  have hl : v+S ≤ 3*N + |S| := add_le_add (hv.2.trans p.chi) (le_abs_self S)
  have h₁ := mul_le_mul hsq he₁ (by positivity) (by positivity)
  have h₂ := mul_le_mul hl he₂ (by positivity) (by positivity)
  have htot := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA.le
  unfold highLogIntegrand
  linarith only [htot, hs]

theorem budget_high {m h : ℕ} {b : Bool} {N a c A S : ℝ}
    (p : BudgetParams m h b N a c) (hA : 0 < A) :
    (∫ x in Real.exp a..Real.exp c,
      |deriv (gaussWeight m h b) x| * sourceMajorant A S (Real.exp a) x) ≤
      2 + A * (64 * N ^ 2 + 8 * N + 2 * |S|) * Real.exp (-(N / 8)) := by
  let W := wide (heatTime h) (center m h b)
  let V := wide (heatTime h) (center m h b + 2 * heatTime h)
  let B := A * (16 * N^2) * Real.exp (-(N/8))
  let C := A * (3*N + |S|) * Real.exp (-(N/8)) + 5/4
  have hN := p.npos
  have hb : 0 ≤ B := by unfold B; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  have hw : Continuous W := by unfold W wide; fun_prop
  have hv : Continuous V := by unfold V wide; fun_prop
  have hbw : Continuous (fun v => C * W v) := continuous_const.mul hw
  have hbv : Continuous (fun v => B * V v) := continuous_const.mul hv
  have hcont : Continuous (highLogIntegrand m h b A S a) := by
    unfold highLogIntegrand scoreSlope scoreDrift scoreBell
    fun_prop
  change (∫ x in Real.exp a..Real.exp c, highIntegrand m h b A S a x) ≤ _
  rw [high_change]
  calc
    _ ≤ ∫ v in a..c, B * V v + C * W v :=
      intervalIntegral.integral_mono_on p.ac (hcont.intervalIntegrable a c)
        ((hbv.add hbw).intervalIntegrable a c) (fun _ hx => high_point (S := S) p hA hx)
    _ = B * (∫ v in a..c, V v) + C * (∫ v in a..c, W v) := by
      rw [intervalIntegral.integral_add (hbv.intervalIntegrable a c) (hbw.intervalIntegrable a c),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ B * (3/2) + C * (3/2) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (high_wide_integral p.tpos p.ac (center m h b + 2 * heatTime h)) hb)
        (mul_le_mul_of_nonneg_left (high_wide_integral p.tpos p.ac (center m h b)) hc)
    _ ≤ _ := by
      have hgap : 0 ≤ A * (40 * N^2 + 7/2 * N + 1/2 * |S|) * Real.exp (-(N/8)) := by
        positivity
      unfold B C
      linarith only [hgap]

/-!
The continuous main term. In logarithmic coordinates f(x) dx has total
mass exp(y/2 + t/4). One wider Gaussian controls both omitted tails.
-/
private def tiltedScore (m h : ℕ) (b : Bool) (v : ℝ) : ℝ :=
  Real.exp (v / 2) * scoreBell m h b v

private theorem tiltedScore_total (m h : ℕ) (b : Bool) (ht : 0 < heatTime h) :
    Integrable (tiltedScore m h b) ∧
      (∫ v : ℝ, tiltedScore m h b v) = exactMain m h b := by
  let d := 1 / (4 * heatTime h)
  let z := center m h b + heatTime h
  let W := Real.sqrt (4 * Real.pi * heatTime h)
  have hd : 0 < d := by unfold d; positivity
  have hw : 0 < W := by unfold W; positivity
  have he : tiltedScore m h b = fun v : ℝ =>
      exactMain m h b * (Real.exp (-d * (v - z)^2) / W) := by
    funext v
    have hshift : v / 2 + -((v - center m h b)^2) / (4 * heatTime h) =
        center m h b / 2 + heatTime h / 4 + -d * (v - z)^2 := by
      unfold d z
      field_simp
      <;> ring
    unfold tiltedScore scoreBell exactMain W
    rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, hshift]
  rw [he]
  constructor
  · exact (((integrable_exp_neg_mul_sq hd).comp_sub_right z).div_const W).const_mul _
  · rw [integral_const_mul, integral_div]
    have hi := integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ => Real.exp (-d * x ^ 2)) z
    rw [hi, integral_gaussian]
    have hq : Real.pi / d = 4 * Real.pi * heatTime h := by
      unfold d
      field_simp
      <;> ring
    rw [hq]
    change exactMain m h b * (W / W) = exactMain m h b
    rw [div_self hw.ne', mul_one]

private theorem tiltedScore_change (m h : ℕ) (b : Bool) (a c : ℝ) :
    (∫ x in Real.exp a..Real.exp c, gaussWeight m h b x) =
      ∫ v in a..c, tiltedScore m h b v := by
  have hc : ContinuousOn (gaussWeight m h b) (Real.exp '' Set.uIcc a c) := by
    apply (gaussWeight_smooth m h b).continuousOn.mono
    rintro _ ⟨x, _, rfl⟩
    exact Real.exp_pos x
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [← he]
  apply intervalIntegral.integral_congr
  intro v _
  change gaussWeight m h b (Real.exp v) * Real.exp v = tiltedScore m h b v
  rw [gaussWeight_exp, tiltedScore, mul_right_comm,
    ← Real.exp_add, show -(v / 2) + v = v / 2 by ring]

private theorem tiltedScore_loss {m h : ℕ} {b : Bool} {N a c : ℝ}
    (p : BudgetParams m h b N a c) :
    0 ≤ exactMain m h b - (∫ v in a..c, tiltedScore m h b v) ∧
    exactMain m h b - (∫ v in a..c, tiltedScore m h b v) ≤
      2 * Real.exp (-(N/8)) := by
  let D := (Set.Ioc a c)ᶜ
  let W := wide (heatTime h) (center m h b + heatTime h)
  have hD : MeasurableSet D := measurableSet_Ioc.compl
  obtain ⟨hi, htot⟩ := tiltedScore_total m h b p.tpos
  obtain ⟨hw, hmass⟩ := wide_integral p.tpos (center m h b + heatTime h)
  have hs : exactMain m h b - (∫ v in a..c, tiltedScore m h b v) =
      ∫ v in D, tiltedScore m h b v := by
    rw [intervalIntegral.integral_of_le p.ac, ← htot,
      ← integral_add_compl (s := Set.Ioc a c) measurableSet_Ioc hi]
    exact add_sub_cancel_left _ _
  rw [hs]
  constructor
  · have ht := p.tpos
    exact setIntegral_nonneg hD (fun _ _ => by unfold tiltedScore scoreBell; positivity)
  have hw' : Integrable (fun v => Real.exp (-(N/8)) * W v) :=
    hw.const_mul _
  calc
    _ ≤ ∫ v in D, Real.exp (-(N/8)) * W v := by
      apply setIntegral_mono_on hi.integrableOn hw'.integrableOn hD
      intro v hv
      refine p.bell_tail (v := v) ?_
      rcases le_or_gt v a with lo | hi'
      · exact Or.inl lo
      · exact Or.inr (le_of_not_gt fun hcv => hv ⟨hi', hcv.le⟩)
    _ ≤ ∫ v : ℝ, Real.exp (-(N/8)) * W v := by
      apply setIntegral_le_integral hw'
      refine Filter.Eventually.of_forall fun v => ?_
      change 0 ≤ Real.exp (-(N/8)) * W v
      have ht := p.tpos
      unfold W wide
      positivity
    _ ≤ _ := by
      unfold W
      rw [integral_const_mul, hmass, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem budget_main_ibp (m h : ℕ) (b : Bool) {a c : ℝ} (hac : a ≤ c) :
    (∫ x in Real.exp a..Real.exp c, deriv (gaussWeight m h b) x * x) =
      Real.exp c * gaussWeight m h b (Real.exp c) -
      Real.exp a * gaussWeight m h b (Real.exp a) -
      ∫ v in a..c, tiltedScore m h b v := by
  have incl : Set.uIcc (Real.exp a) (Real.exp c) ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le (Real.exp_le_exp.mpr hac)]
    exact fun _ hx => (Real.exp_pos a).trans_le hx.1
  have hd : ∀ x ∈ Set.uIcc (Real.exp a) (Real.exp c),
      HasDerivAt (gaussWeight m h b) (deriv (gaussWeight m h b) x) x := by
    intro x hx
    exact ((gaussWeight_smooth m h b).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds (incl hx))).hasDerivAt
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => x) (u' := fun _ => 1) (v := gaussWeight m h b)
    (v' := deriv (gaussWeight m h b)) (fun x _ => hasDerivAt_id' x) hd
    intervalIntegrable_const ((gaussWeight_deriv_continuous m h b).mono incl).intervalIntegrable
  simp only [one_mul] at hi
  rw [← tiltedScore_change, ← hi]
  exact intervalIntegral.integral_congr fun x _ => mul_comm _ _

theorem budget_main {m h : ℕ} {b : Bool} {N a c : ℝ}
    (p : BudgetParams m h b N a c) :
    |exactMain m h b + ∫ x in Real.exp a..Real.exp c,
      deriv (gaussWeight m h b) x * x| ≤ 4 * Real.exp (-(N / 8)) := by
  have hleft := p.boundary_tail (v := a) (Or.inl le_rfl)
  have hright := p.boundary_tail (v := c) (Or.inr le_rfl)
  rw [mul_comm (gaussWeight m h b (Real.exp a))] at hleft
  rw [mul_comm (gaussWeight m h b (Real.exp c))] at hright
  obtain ⟨hal, hau⟩ := abs_le.mp hleft
  obtain ⟨hcl, hcu⟩ := abs_le.mp hright
  obtain ⟨hlo, hhi⟩ := tiltedScore_loss p
  rw [budget_main_ibp m h b p.ac]
  exact abs_le.mpr ⟨by linarith only [hal,hau,hcl,hcu,hlo,hhi],
    by linarith only [hal,hau,hcl,hcu,hlo,hhi]⟩

/-! Uniform real Gaussian bound for the actual score. The last estimate
    uses exp(N/8) ≥ (N/24)^3 and a single explicit size condition. -/
private theorem log_primeCut (m : ℕ) :
    Real.log (primeCut m) = 4 * (m : ℝ) ^ 2 * Real.log 2 := by
  unfold primeCut
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  <;> ring

private theorem parameters_of_width {m h : ℕ} (hm : (1024 : ℝ) ≤ m)
    (hh : h ∈ widths m) (b : Bool) :
    BudgetParams m h b ((m : ℝ)^2) (2 * (m : ℝ)^2 / 3) (Real.log (primeCut m)) := by
  obtain ⟨_,_,hl,hu⟩ := Finset.mem_filter.mp hh
  have hlo : (4 : ℝ) * m ≤ (h : ℝ)^2 := by exact_mod_cast hl
  have hup : (4 : ℝ) * h ≤ m := by exact_mod_cast hu
  have hm0 : (0 : ℝ) < m := by linarith
  have hm2 : (1024 : ℝ) ≤ (m : ℝ)^2 := by nlinarith
  have ht : heatTime h = (h : ℝ)^2 / 4 + 1 / 8 := by
    unfold heatTime timeParam
    push_cast <;> rfl
  have hu2 := pow_le_pow_left₀ (by positivity) hup 2
  have hcen : center m h b = (m : ℝ) ^ 2 +
      (if b then (h : ℝ) / (2 * (m : ℝ)) else 0) := by
    cases b <;> simp [center, centerParam]
  have hrat : (h : ℝ) / (2 * (m : ℝ)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hm2, by linarith, by linarith, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hcen]
    apply le_add_of_nonneg_right
    split <;> positivity
  · rw [hcen]
    apply add_le_add le_rfl
    split
    · exact hrat
    · norm_num
  · rw [log_primeCut]
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]
  · rw [log_primeCut]
    have hlog : Real.log 2 ≤ (3 : ℝ) / 4 := by linarith [Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]

private theorem poly_exp_bound {A S N : ℝ} (hA : 0 < A) (hn : 1 ≤ N)
    (hsize : 24 ^ 3 * (8 + A * (72 + 2 * |S|)) ≤ N) :
    (6 + 2 * N + A * (64 * N ^ 2 + 8 * N + 2 * |S|)) * Real.exp (-(N / 8)) ≤ 1 := by
  have hn0 : 0 < N := by linarith
  have hsq : N ≤ N ^ 2 := by nlinarith
  have hc : 6 + 2 * N ≤ 8 * N ^ 2 := by linarith
  have hp : 64 * N ^ 2 + 8 * N + 2 * |S| ≤ (72 + 2 * |S|) * N ^ 2 := by
    linarith only [hsq, mul_le_mul_of_nonneg_left (hn.trans hsq) (abs_nonneg S)]
  have he : N / 24 ≤ Real.exp (N / 24) := by linarith [Real.add_one_le_exp (N / 24)]
  have hcub := pow_le_pow_left₀ (by positivity) he 3
  have hex : Real.exp (N / 24) ^ 3 = Real.exp (N / 8) := by
    rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> ring
  rw [hex] at hcub
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  calc
    _ ≤ (8 + A * (72 + 2 * |S|)) * N ^ 2 := by
      linarith only [hc, mul_le_mul_of_nonneg_left hp hA.le]
    _ ≤ (N / 24) ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right hsize (sq_nonneg N)]
    _ ≤ _ := hcub

/-- The window begins at exp(2m²/3). The index is independent of the width and shift. -/
theorem gaussianBudget_proof : GaussianBudget := by
  intro A S hA
  let L : ℝ := 24 ^ 3 * (8 + A * (72 + 2 * |S|))
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1024 (max (2 * (40 : ℝ)^8) L))
  refine ⟨k, ?_⟩
  intro m hm h hh b
  let N := (m : ℝ)^2
  let a := 2 * N / 3
  let c := Real.log (primeCut m)
  have hbase := hk.trans (by exact_mod_cast hm : (k : ℝ) ≤ m)
  have hm' : (1024 : ℝ) ≤ m := (le_max_left _ _).trans hbase
  have hmN : (m : ℝ) ≤ N := by unfold N; nlinarith
  have hL : L ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hbase.trans hmN))
  have hcut : 2 * (40 : ℝ)^8 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hbase.trans hmN))
  have p : BudgetParams m h b N a c := parameters_of_width hm' hh b
  have hp : (0 : ℝ) < primeCut m := by unfold primeCut; positivity
  have hX : Real.exp c = primeCut m := Real.exp_log hp
  have hT : (40 : ℝ)^8 ≤ Real.exp a := by
    linarith only [p.left, hcut, Real.add_one_le_exp a]
  have hTX : Real.exp a ≤ primeCut m := (Real.exp_le_exp.mpr p.ac).trans hX.le
  refine ⟨Real.exp a, hT, hTX, ?_⟩
  have he := poly_exp_bound (A := A) (S := S) (N := N) hA
    (by linarith [p.large]) hL
  have h₁ := budget_main p
  have h₂ := budget_boundary p
  have h₃ := budget_low p
  have h₄ := budget_high (A := A) (S := S) p hA
  rw [hX] at h₁ h₂ h₄
  simp only [gaussianBudget]
  linarith only [he, h₁, h₂, h₃, h₄]

end
end QQRHPrimeRootArithmetic.PartB
