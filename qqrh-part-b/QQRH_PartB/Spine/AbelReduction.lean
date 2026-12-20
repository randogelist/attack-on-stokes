import QQRH_PartB.Spine.PrimePowers
import QQRH_PartB.Spine.Variation
import QQRH_PartB.Spine.RawEndpoint

/-! A sufficient estimate involving only real Gaussian integrals. -/
namespace QQRHPrimeRootArithmetic.PartB
open RHRed.Box MeasureTheory
noncomputable section

def sourceMajorant (A S T x : ℝ) : ℝ :=
  A * (x * Real.log (x*T) ^ 2 / T + Real.log x + S) + 2 * Real.sqrt x

def gaussianBudget (A S T : ℝ) (m h : ℕ) (b : Bool) : ℝ :=
  let X := primeCut m
  let f := gaussWeight m h b
  |exactMain m h b + ∫ x in T..X, deriv f x * x| +
    f X * (Real.log 4 * X) +
    (∫ x in (1 : ℝ)..T, |deriv f x| * (Real.log 4 * x)) +
    (∫ x in T..X, |deriv f x| * sourceMajorant A S T x)

/-- A sufficient analytic estimate. Everything here uses only the real
    Gaussian, an integer cutoff, logarithms and the indicated integrals. -/
def GaussianBudget : Prop :=
  ∀ A S : ℝ, 0 < A → ∃ N : ℕ, ∀ m ≥ N, ∀ h ∈ widths m, ∀ b : Bool,
    ∃ T : ℝ, (40 : ℝ) ^ 8 ≤ T ∧ T ≤ primeCut m ∧ gaussianBudget A S T m h b ≤ 3

private theorem box_cont {T : ℝ} (hT : 2 ≤ T) : Continuous (boxSum hT) := by
  unfold boxSum
  refine continuous_finsetSum (f := fun z v => (wave z v).re) _ ?_
  intro z hz
  have hz' := (zeros_finite hT).mem_toFinset.mp hz
  have hc : Continuous (wave z) :=
    continuous_const.mul ((Complex.continuous_ofReal_cpow_const hz'.1).div_const z)
  exact Complex.continuous_re.comp hc

theorem wave_x_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 2 ≤ T) (X : ℝ),
      4 ≤ T → T ≤ X → ∀ (m h : ℕ) (b : Bool), 1 ≤ heatTime h →
        Real.sqrt (heatTime h) * |∫ x in T..X,
          deriv (gaussWeight m h b) x * boxSum hT x| ≤ C := by
  obtain ⟨C,hC,h⟩ := wave_uniform
  refine ⟨C,hC,?_⟩
  intro T hT X h4 hTX m k b ht
  have ht0 : 0 < T := by linarith
  have hx0 : 0 < X := by linarith
  let g := fun x => deriv (gaussWeight m k b) x * boxSum hT x
  have hc : ContinuousOn g (Real.exp '' Set.uIcc (Real.log T) (Real.log X)) := by
    refine ((gaussWeight_deriv_continuous m k b).mul (box_cont hT).continuousOn).mono ?_
    rintro _ ⟨u,_,rfl⟩
    exact Real.exp_pos u
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [Real.exp_log ht0, Real.exp_log hx0] at he
  have hw := h T hT (Real.log T) (Real.log X) (by rwa [Real.exp_log ht0])
    (Real.log_le_log ht0 hTX) m k b ht
  change Real.sqrt (heatTime k) * |∫ x in T..X, g x| ≤ C
  rw [← he]
  have hid (v : ℝ) : (g ∘ Real.exp) v * Real.exp v =
      Real.exp v * deriv (gaussWeight m k b) (Real.exp v) * boxSum hT (Real.exp v) := by
    simp only [Function.comp_apply, g]
    ring
  simp_rw [hid]
  exact hw

private theorem low_error {m h : ℕ} {b : Bool} {T : ℝ} (hT : 1 ≤ T) :
    |∫ x in (1 : ℝ)..T, deriv (gaussWeight m h b) x * Chebyshev.theta x| ≤
      ∫ x in (1 : ℝ)..T, |deriv (gaussWeight m h b) x| * (Real.log 4 * x) := by
  have hd : ContinuousOn (deriv (gaussWeight m h b)) (Set.Icc 1 T) :=
    (gaussWeight_deriv_continuous m h b).mono fun _ hx => zero_lt_one.trans_le hx.1
  have hi : IntervalIntegrable (fun x => deriv (gaussWeight m h b) x * Chebyshev.theta x)
      volume 1 T := Chebyshev.theta_mono.intervalIntegrable.continuousOn_mul
        (by rwa [Set.uIcc_of_le hT])
  refine (intervalIntegral.abs_integral_le_integral_abs hT).trans ?_
  refine intervalIntegral.integral_mono_on hT hi.abs
    ((hd.abs.mul (continuousOn_const.mul continuousOn_id)).intervalIntegrable_of_Icc hT) ?_
  intro x hx
  rw [abs_mul, abs_of_nonneg (Chebyshev.theta_nonneg x)]
  exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by linarith [hx.1]))
    (abs_nonneg _)

private theorem budget_controls_raw {m h : ℕ} {b : Bool} {T A S : ℝ} (hT : 2 ≤ T)
    (hTX : T ≤ primeCut m)
    (hsource : ∀ x : ℝ, T ≤ x →
      |Chebyshev.theta x - x + boxSum hT x| ≤ sourceMajorant A S T x) :
    |raw m h b| ≤ gaussianBudget A S T m h b + 1 / 2 +
      |∫ x in T..primeCut m, deriv (gaussWeight m h b) x * boxSum hT x| := by
  let X := primeCut m
  let f := gaussWeight m h b
  let q := Chebyshev.theta
  let D := deriv f
  let w := boxSum hT
  let R := fun x => q x - x + w x
  have ht1 : 1 ≤ T := by linarith
  have hx1 : 1 ≤ X := ht1.trans hTX
  have hx0 : 0 < X := by linarith
  have hd {l r : ℝ} (hl : 1 ≤ l) : ContinuousOn D (Set.Icc l r) :=
    (gaussWeight_deriv_continuous m h b).mono fun _ hx =>
      (zero_lt_one.trans_le hl).trans_le hx.1
  have hq {l r : ℝ} (hl : 1 ≤ l) (hr : l ≤ r) :
      IntervalIntegrable (fun x => D x * q x) volume l r :=
    Chebyshev.theta_mono.intervalIntegrable.continuousOn_mul
      (by rw [Set.uIcc_of_le hr]; exact hd hl)
  have he : |f X * q X| ≤ f X * (Real.log 4 * X) := by
    have hf : 0 ≤ f X := by unfold f gaussWeight; positivity
    rw [abs_mul, abs_of_nonneg hf, abs_of_nonneg (Chebyshev.theta_nonneg X)]
    exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx0.le) hf
  have hi : IntervalIntegrable (fun x => D x * x) volume T X :=
    ((hd ht1).mul continuousOn_id).intervalIntegrable_of_Icc hTX
  have hw : IntervalIntegrable (fun x => D x * w x) volume T X :=
    ((hd ht1).mul (box_cont hT).continuousOn).intervalIntegrable_of_Icc hTX
  have hsplit : (fun x => D x * R x) = fun x => D x * q x - D x * x + D x * w x := by
    funext x
    unfold R
    ring
  have hr : IntervalIntegrable (fun x => D x * R x) volume T X := by
    rw [hsplit]
    exact ((hq ht1 hTX).sub hi).add hw
  have hmaj : ContinuousOn (sourceMajorant A S T) (Set.Icc T X) := by
    intro x hx
    have ht0 : 0 < T := by linarith
    have hx' : 0 < x := ht0.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    unfold sourceMajorant
    fun_prop (disch := positivity)
  have herr : |∫ x in T..X, D x * R x| ≤
      ∫ x in T..X, |D x| * sourceMajorant A S T x := by
    refine (intervalIntegral.abs_integral_le_integral_abs hTX).trans ?_
    refine intervalIntegral.integral_mono_on hTX hr.abs
      ((hd ht1).abs.mul hmaj |>.intervalIntegrable_of_Icc hTX) ?_
    intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hsource x hx.1) (abs_nonneg _)
  have hl := low_error (m := m) (h := h) (b := b) ht1
  have hid : (∫ x in T..X, D x * R x) =
      (∫ x in T..X, D x * q x) - (∫ x in T..X, D x * x) +
        (∫ x in T..X, D x * w x) := by
    rw [hsplit, intervalIntegral.integral_add ((hq ht1 hTX).sub hi) hw,
      intervalIntegral.integral_sub (hq ht1 hTX) hi]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hq le_rfl ht1) (hq ht1 hTX)
  have hraw : raw m h b = exactMain m h b - 1 / 2 -
      (f X * q X - ∫ x in (1 : ℝ)..X, D x * q x) := by
    rw [intervalIntegral.integral_of_le hx1]
    exact raw_abel m h b
  have hmain := le_abs_self (exactMain m h b + ∫ x in T..X, D x * x)
  have hneg := neg_le_abs (exactMain m h b + ∫ x in T..X, D x * x)
  have hw₁ := le_abs_self (∫ x in T..X, D x * w x)
  have hw₂ := neg_le_abs (∫ x in T..X, D x * w x)
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp herr
  simp only [gaussianBudget]
  apply abs_le.mpr
  constructor <;> linarith only [hmain,hneg,hw₁,hw₂,hl₁,hl₂,he₁,he₂,hr₁,hr₂,hid,hadj,hraw]

theorem eventualRaw_of_budget (B : GaussianBudget) : EventualRaw := by
  obtain ⟨A,S,hA,hsrc⟩ := source_envelope
  obtain ⟨N,hN⟩ := B A S hA
  obtain ⟨C,hC,hw⟩ := wave_x_bound
  obtain ⟨k,hk⟩ := exists_nat_ge ((4*C+1)^2)
  refine ⟨max N (max 1 k), ?_⟩
  intro m hm h hh b
  obtain ⟨T,hT,hTX,hb⟩ := hN m ((le_max_left _ _).trans hm) h hh b
  have ht2 : 2 ≤ T := by linarith
  have hm1 : 1 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmk : k ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have ht : (m : ℝ) ≤ heatTime h := by
    have hnat : 4 * m ≤ h ^ 2 := (Finset.mem_filter.mp hh).2.2.1
    have hsq : (4 : ℝ) * m ≤ (h : ℝ) ^ 2 := by exact_mod_cast hnat
    unfold heatTime timeParam
    push_cast
    linarith
  have ht1 : 1 ≤ heatTime h := le_trans (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) ht
  have hbig : 4*C+1 ≤ Real.sqrt (heatTime h) := by
    have hl := Real.sqrt_le_sqrt (hk.trans
      ((by exact_mod_cast hmk : (k : ℝ) ≤ m).trans ht))
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 4*C+1)] at hl
  have hw' := hw T ht2 _ (by linarith) hTX m h b ht1
  have hsmall : |∫ x in T..primeCut m,
      deriv (gaussWeight m h b) x * boxSum ht2 x| ≤ 1 / 4 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < Real.sqrt (heatTime h))
    exact hw'.trans (by linarith)
  have hp := budget_controls_raw (m := m) (h := h) (b := b) ht2 hTX
    (A := A) (S := S) (hsrc T ht2 hT)
  linarith only [hp, hb, hsmall]

end
end QQRHPrimeRootArithmetic.PartB
