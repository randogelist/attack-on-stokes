import QQRH_PartB.Spine.GaussianDerivative
import QQRH_PartB.Spine.GaussianAbel
import RHRed.LocalCap
import RHRed.Mass

/-!
The finite explicit formula in logarithmic coordinates. Integrate the
oscillatory factor before taking absolute values. This saves one factor
of the ordinate and uses the existing finite box mass with no numerical
value required. The height input is supplied by the project's
`lowHeightExclusion` in Spine.LowHeight.
-/
namespace QQRHPrimeRootArithmetic.PartB
open RHRed.Box MeasureTheory
noncomputable section

def logWave {T : ℝ} (hT : 2 ≤ T) (v : ℝ) : ℝ :=
  Real.exp (-(v/2)) * boxSum hT (Real.exp v)

def wavePrimitiveTerm (z : ℂ) (v : ℝ) : ℝ :=
  ((mult z : ℂ) * (Complex.exp ((v : ℂ) * (z - 1/2)) / z) / (z - 1/2)).re

def wavePrimitive {T : ℝ} (hT : 2 ≤ T) (v : ℝ) : ℝ :=
  ∑ z ∈ (zeros_finite hT).toFinset, wavePrimitiveTerm z v

private theorem shifted_norm {z : ℂ} (hg : 1 < |z.im|) :
    1 < ‖z - 1 / 2‖ := by
  refine hg.trans_le ?_
  simpa using Complex.abs_im_le_norm (z - 1 / 2)

private theorem shifted_ratio {z : ℂ} (hg : 1 < |z.im|) :
    2 * ‖z + 1‖ ≤ 5 * ‖z - 1 / 2‖ := by
  have ha := norm_add_le (z - 1 / 2) (((3/2 : ℝ) : ℂ))
  rw [Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/2)] at ha
  have he : z - 1 / 2 + (((3/2 : ℝ) : ℂ)) = z + 1 := by
    push_cast
    ring
  rw [he] at ha
  linarith only [ha, shifted_norm hg]

private theorem exp_shifted_wave (z : ℂ) (v : ℝ) :
    Complex.exp ((v : ℂ) * (z - 1 / 2)) =
      (Real.exp (-(v/2)) : ℂ) * ((Real.exp v : ℂ) ^ z) := by
  have hn : (Real.exp v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log (Real.exp_pos v).le,
    Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wavePrimitiveTerm_deriv {z : ℂ} (hg : 1 < |z.im|) (v : ℝ) :
    HasDerivAt (wavePrimitiveTerm z)
      (Real.exp (-(v/2)) * (wave z (Real.exp v)).re) v := by
  have hw : z - 1 / 2 ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans (shifted_norm hg))
  have hd := ((((hasDerivAt_id' (v : ℂ)).mul_const (z - 1 / 2)).cexp.div_const z).const_mul
    (mult z : ℂ)).div_const (z - 1 / 2)
  have hcancel :
      (mult z : ℂ) * (Complex.exp ((v : ℂ) * (z - 1/2)) * (1 * (z - 1/2)) / z) /
          (z - 1/2) = (Real.exp (-(v/2)) : ℂ) * wave z (Real.exp v) := by
    rw [exp_shifted_wave, RHRed.Box.wave]
    apply (div_eq_iff hw).mpr
    simp only [div_eq_mul_inv]
    ring
  rw [hcancel] at hd
  have hre : ((Real.exp (-(v/2)) : ℂ) * wave z (Real.exp v)).re =
      Real.exp (-(v/2)) * (wave z (Real.exp v)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hre]
  exact hd.real_of_complex

theorem wavePrimitive_deriv {T : ℝ} (hT : 2 ≤ T)
    (gap : ∀ z ∈ zeros T, 1 < |z.im|) (v : ℝ) :
    HasDerivAt (wavePrimitive hT) (logWave hT v) v := by
  unfold logWave boxSum wavePrimitive
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u := (zeros_finite hT).toFinset) (A := wavePrimitiveTerm)
    (A' := fun z => Real.exp (-(v/2)) * (wave z (Real.exp v)).re)
    (fun z hz => wavePrimitiveTerm_deriv (gap z ((zeros_finite hT).mem_toFinset.mp hz)) v)

private theorem shifted_cap {T v : ℝ} (hv : 4 ≤ Real.exp v)
    {z : ℂ} (hz : z ∈ zeros T) :
    ‖Complex.exp ((v : ℂ) * (z - 1/2))‖ ≤ 2 := by
  have hc := cap hv hz
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_mul] at hc
  have he : ((v : ℂ) * (z - 1/2)).re = v * z.re - v * (1/2) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, mul_sub]
  rw [Complex.norm_exp, he, Real.exp_sub]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hc

theorem wavePrimitiveTerm_bound {T v : ℝ} (hv : 4 ≤ Real.exp v)
    {z : ℂ} (hz : z ∈ zeros T) (hg : 1 < |z.im|) :
    |wavePrimitiveTerm z v| ≤ 5 * weight z := by
  have hd : 0 < ‖z - 1/2‖ := zero_lt_one.trans (shifted_norm hg)
  have hp : 0 < ‖z + 1‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm (z + 1))
    rw [Complex.add_re, Complex.one_re]
    linarith [hz.1]
  have hm := mult_nonneg z
  have hc := shifted_cap hv hz
  unfold wavePrimitiveTerm
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_of_nonneg hm, norm_div]
  calc
    _ ≤ mult z * (2 / ‖z‖) / ‖z - 1/2‖ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (norm_nonneg _)) hm) hd.le
    _ = (mult z / ‖z‖ * 2) / ‖z - 1/2‖ := by ring
    _ ≤ 5 * weight z := by
      unfold weight
      rw [← mul_div_assoc, div_le_div_iff₀ hd hp]
      have h := mul_le_mul_of_nonneg_left (shifted_ratio hg)
        (div_nonneg hm (norm_nonneg z))
      linarith only [h]

theorem wavePrimitive_bound {T v M : ℝ} (hT : 2 ≤ T)
    (gap : ∀ z ∈ zeros T, 1 < |z.im|)
    (mass : (∑ z ∈ (zeros_finite hT).toFinset, weight z) ≤ M)
    (hv : 4 ≤ Real.exp v) :
    |wavePrimitive hT v| ≤ 5 * M := by
  unfold wavePrimitive
  calc
    _ ≤ ∑ z ∈ (zeros_finite hT).toFinset, |wavePrimitiveTerm z v| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ (zeros_finite hT).toFinset, 5 * weight z := by
      apply Finset.sum_le_sum
      intro z hz
      have hz' := (zeros_finite hT).mem_toFinset.mp hz
      exact wavePrimitiveTerm_bound hv hz' (gap z hz')
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left mass (by norm_num)

theorem logWave_continuous {T : ℝ} (hT : 2 ≤ T) :
    Continuous (logWave hT) := by
  have hb : Continuous (boxSum hT) := by
    unfold boxSum
    refine continuous_finsetSum (f := fun z v => (wave z v).re) _ ?_
    intro z hz
    have hz' := (zeros_finite hT).mem_toFinset.mp hz
    have hc : Continuous (wave z) :=
      continuous_const.mul ((Complex.continuous_ofReal_cpow_const hz'.1).div_const z)
    exact Complex.continuous_re.comp hc
  exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x/2)))).mul
    (hb.comp Real.continuous_exp)

private theorem sub_abs_le_sum (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

/-- The only losses are two boundary values and the variation of D. -/
theorem logWave_ibp {T a b M : ℝ} (hT : 2 ≤ T)
    (gap : ∀ z ∈ zeros T, 1 < |z.im|)
    (mass : (∑ z ∈ (zeros_finite hT).toFinset, weight z) ≤ M)
    (ha : 4 ≤ Real.exp a) (hab : a ≤ b)
    {D D' : ℝ → ℝ} (hd : ∀ x, HasDerivAt D (D' x) x) (hc : Continuous D') :
    |∫ v in a..b, D v * logWave hT v| ≤
      5 * M * (|D a| + |D b| + ∫ v in a..b, |D' v|) := by
  let F := wavePrimitive hT
  have hF : ∀ v, HasDerivAt F (logWave hT v) v := wavePrimitive_deriv hT gap
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x =>
    (hF x).continuousAt
  have hbound (v : ℝ) (hv : a ≤ v) : |F v| ≤ 5 * M :=
    wavePrimitive_bound hT gap mass (ha.trans (Real.exp_le_exp.mpr hv))
  have endpoint (x : ℝ) (hx : a ≤ x) : |D x * F x| ≤ |D x| * (5 * M) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg _)
  have hint : |∫ x in a..b, D' x * F x| ≤ (∫ x in a..b, |D' x|) * (5 * M) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hab
      ((hc.mul hcont).abs.intervalIntegrable a b)
      ((hc.abs.mul continuous_const).intervalIntegrable a b) ?_
    intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound x hx.1) (abs_nonneg _)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := D) (u' := D') (v := F) (v' := logWave hT)
    (fun x _ => hd x) (fun x _ => hF x) (hc.intervalIntegrable a b)
    ((logWave_continuous hT).intervalIntegrable a b)
  rw [he]
  refine (sub_abs_le_sum _ _).trans ?_
  have hEnd := (sub_abs_le_sum (D b * F b) (D a * F a)).trans
    (add_le_add (endpoint b hab) (endpoint a le_rfl))
  exact (add_le_add hEnd hint).trans (le_of_eq (by ring))

def scoreBend (m h : ℕ) (b : Bool) (x : ℝ) : ℝ :=
  (scoreDrift m h b x ^ 2 + scoreDrift m h b x / 2 - 1 / (2 * heatTime h)) *
    scoreBell m h b x

/-- All sample parameters share one constant from the existing box mass. -/
theorem gaussWave_ibp
    (height : ∀ (T : ℝ) (z : ℂ), z ∈ zeros T → 1 < |z.im|) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (T : ℝ) (hT : 2 ≤ T) (a b : ℝ),
      4 ≤ Real.exp a → a ≤ b → ∀ (m h : ℕ) (flag : Bool),
      |∫ v in a..b, Real.exp v * deriv (gaussWeight m h flag) (Real.exp v) *
          boxSum hT (Real.exp v)| ≤
        5 * M * (|scoreSlope m h flag a| + |scoreSlope m h flag b| +
          ∫ v in a..b, |scoreBend m h flag v|) := by
  obtain ⟨M, hM, mass⟩ := bounded_mass
  refine ⟨M, hM, ?_⟩
  intro T hT a b ha hab m h flag
  have he (v : ℝ) : Real.exp v * deriv (gaussWeight m h flag) (Real.exp v) *
      boxSum hT (Real.exp v) = scoreSlope m h flag v * logWave hT v := by
    rw [gaussWeight_deriv_exp, logWave]
    ring
  have hc : Continuous (scoreBend m h flag) := by
    unfold scoreBend scoreDrift scoreBell
    fun_prop
  simp_rw [he]
  exact logWave_ibp hT (height T) (mass T hT) ha hab
    (D := scoreSlope m h flag) (D' := scoreBend m h flag)
    (scoreSlope_hasDerivAt m h flag) hc

end
end QQRHPrimeRootArithmetic.PartB
