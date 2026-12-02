import Spine.Bridges.EuclideanSobolev
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
namespace AttackOnStokes.Bridges.EuclideanHeat
open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Topology ContDiff Real
noncomputable section
open EuclideanSobolev
variable {d : ℕ}
abbrev Z (d : ℕ) := ℝ × Space d

/-- Bounded smooth profiles can be evaluated on arbitrarily high frequencies. -/
structure BoundedProfile where
  val : ℝ → ℂ
  smooth : ContDiff ℝ ∞ val
  bounds : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv n val t‖ ≤ C

def BoundedProfile.diff (g : BoundedProfile) : BoundedProfile where
  val := deriv g.val
  smooth := (contDiff_infty_iff_deriv.mp g.smooth).2
  bounds n := by simpa only [← iteratedDeriv_succ'] using g.bounds (n+1)

theorem BoundedProfile.bound (g : BoundedProfile) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖g.val t‖ ≤ C := by
  simpa only [iteratedDeriv_zero] using g.bounds 0

def control (k : Space d) := 1 + ‖k‖ ^ 2
def Moments (b : Space d → ℂ) : Prop :=
  AEStronglyMeasurable b volume ∧ ∀ n : ℕ, Integrable (fun k => control k ^ n * ‖b k‖)

theorem Moments.integrable {b : Space d → ℂ} (h : Moments b) : Integrable b := by
  apply (integrable_norm_iff h.1).mp
  simpa using h.2 0

theorem Moments.bounded_mul {b g : Space d → ℂ} (h : Moments b) (hg : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : ∀ k, ‖g k‖ ≤ C * control k) : Moments (fun k => g k * b k) := by
  refine ⟨hg.mul h.1,fun n => ?_⟩
  have hc : Continuous (control (d:=d)) := by unfold control; fun_prop
  apply ((h.2 (n+1)).const_mul C).mono' ((hc.pow n).aestronglyMeasurable.mul (hg.mul h.1).norm)
  filter_upwards with k
  have hp : 0 ≤ control k := by unfold control; positivity
  change ‖control k ^ n * ‖g k * b k‖‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity),norm_mul,pow_succ]
  calc
    _ ≤ control k ^ n * ((C * control k) * ‖b k‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)) (pow_nonneg hp _)
    _ = _ := by ring

/-- The two real linear forms are time frequency and spatial phase. -/
structure Frequencies (d : ℕ) where
  form : Space d → Z d →L[ℝ] ℝ
  continuous : Continuous form
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖form k‖ ≤ C * control k

def Frequencies.factor (L : Frequencies d) (y : Z d) (k : Space d) : ℂ := Complex.ofReal (L.form k y)

theorem Frequencies.factor_moments (L : Frequencies d) (y : Z d) {b : Space d → ℂ} (h : Moments b) :
    Moments (fun k => L.factor y k * b k) := by
  obtain ⟨C,hC,H⟩ := L.bound
  apply h.bounded_mul (C:=C * ‖y‖)
  · exact (Complex.continuous_ofReal.comp (L.continuous.clm_apply continuous_const)).aestronglyMeasurable
  · intro k
    simp only [factor,Complex.norm_real]
    calc
      _ ≤ ‖L.form k‖ * ‖y‖ := (L.form k).le_opNorm y
      _ ≤ C * control k * ‖y‖ := mul_le_mul_of_nonneg_right (H k) (norm_nonneg y)
      _ = _ := by ring

def value (L K : Frequencies d) (g h : BoundedProfile) (b : Space d → ℂ) (z : Z d) (k : Space d) : ℂ :=
  g.val (L.form k z) * h.val (K.form k z) * b k

def slope (L K : Frequencies d) (g h : BoundedProfile) (b : Space d → ℂ) (z : Z d) (k : Space d) : Z d →L[ℝ] ℂ :=
  (L.form k).smulRight (value L K g.diff h b z k) + (K.form k).smulRight (value L K g h.diff b z k)

theorem value_hasFDeriv (L K : Frequencies d) (g h : BoundedProfile) (b : Space d → ℂ) (z : Z d) (k : Space d) :
    HasFDerivAt (fun w => value L K g h b w k) (slope L K g h b z k) z := by
  have hg := ((g.smooth.differentiable (by simp)).differentiableAt (x:=L.form k z)).hasDerivAt.hasFDerivAt.comp z (L.form k).hasFDerivAt
  have hh := ((h.smooth.differentiable (by simp)).differentiableAt (x:=K.form k z)).hasDerivAt.hasFDerivAt.comp z (K.form k).hasFDerivAt
  apply ((hg.mul hh).mul_const (b k)).congr_fderiv
  apply ContinuousLinearMap.ext; intro y
  simp [slope,value,BoundedProfile.diff,ContinuousLinearMap.smulRight_apply,Complex.real_smul,smul_eq_mul]
  ring

theorem value_meas (L K : Frequencies d) (g h : BoundedProfile) {b : Space d → ℂ} (hb : Moments b) (z : Z d) :
    AEStronglyMeasurable (value L K g h b z) volume :=
  ((g.smooth.continuous.comp (L.continuous.clm_apply continuous_const)).aestronglyMeasurable.mul
    (h.smooth.continuous.comp (K.continuous.clm_apply continuous_const)).aestronglyMeasurable).mul hb.1

theorem value_bound (L K : Frequencies d) (g h : BoundedProfile) (b : Space d → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z k, ‖value L K g h b z k‖ ≤ C * ‖b k‖ := by
  obtain ⟨A,hA,hg⟩ := g.bound
  obtain ⟨B,hB,hh⟩ := h.bound
  refine ⟨A*B,mul_nonneg hA hB,fun z k => ?_⟩
  simp only [value,norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hg _) (hh _) (norm_nonneg _) hA) (norm_nonneg _)

theorem slope_bound (L K : Frequencies d) (g h : BoundedProfile) (b : Space d → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z k, ‖slope L K g h b z k‖ ≤ C * (control k * ‖b k‖) := by
  obtain ⟨A,hA,hL⟩ := L.bound
  obtain ⟨B,hB,hK⟩ := K.bound
  obtain ⟨P,hP,hg⟩ := value_bound L K g.diff h b
  obtain ⟨Q,hQ,hh⟩ := value_bound L K g h.diff b
  refine ⟨A*P+B*Q,by positivity,fun z k => ?_⟩
  apply (norm_add_le _ _).trans
  simp only [ContinuousLinearMap.norm_smulRight_apply]
  have hpos : 0 ≤ control k := by unfold control; positivity
  calc
    _ ≤ (A * control k) * (P * ‖b k‖) + (B * control k) * (Q * ‖b k‖) :=
      add_le_add (mul_le_mul (hL _) (hg _ _) (norm_nonneg _) (by positivity)) (mul_le_mul (hK _) (hh _ _) (norm_nonneg _) (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem slope_meas (L K : Frequencies d) (g h : BoundedProfile) {b : Space d → ℂ} (hb : Moments b) (z : Z d) :
    AEStronglyMeasurable (slope L K g h b z) volume := by
  have bil : Continuous (fun p : (Z d →L[ℝ] ℝ) × ℂ => p.1.smulRight p.2) := (ContinuousLinearMap.smulRightL ℝ (Z d) ℂ).continuous₂
  have H (Q : Frequencies d) (a : Space d → ℂ) (ha : AEStronglyMeasurable a volume) : AEStronglyMeasurable (fun k => (Q.form k).smulRight (a k)) volume :=
    by
      have hp : AEStronglyMeasurable (fun k => (Q.form k,a k)) volume := Q.continuous.aestronglyMeasurable.prodMk ha
      exact Continuous.comp_aestronglyMeasurable (g := fun p : (Z d →L[ℝ] ℝ) × ℂ => p.1.smulRight p.2) (f := fun k => (Q.form k,a k)) bil hp
  exact (H L _ (value_meas L K g.diff h hb z)).add (H K _ (value_meas L K g h.diff hb z))

theorem derivative (L K : Frequencies d) (g h : BoundedProfile) {b : Space d → ℂ} (hb : Moments b) (z : Z d) :
    HasFDerivAt (fun w => ∫ k, value L K g h b w k) (∫ k, slope L K g h b z k) z ∧
      Integrable (slope L K g h b z) := by
  obtain ⟨C,hC,H⟩ := slope_bound L K g h b
  obtain ⟨B,hB,Hb⟩ := value_bound L K g h b
  have hc : Integrable (fun k => C * (control k * ‖b k‖)) := by simpa only [pow_one] using (hb.2 1).const_mul C
  have hi : Integrable (value L K g h b z) := (hb.integrable.norm.const_mul B).mono' (value_meas _ _ _ _ hb _) (.of_forall fun k => Hb z k)
  refine ⟨?_,hc.mono' (slope_meas _ _ _ _ hb _) (.of_forall fun k => H z k)⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=Set.univ) Filter.univ_mem
    (.of_forall fun w => value_meas _ _ _ _ hb w) hi (slope_meas _ _ _ _ hb _)
    (.of_forall fun k w _ => H w k) hc (.of_forall fun k w _ => value_hasFDeriv L K g h b w k)

theorem synthesis_smooth_nat (n : ℕ) (L K : Frequencies d) : ∀ (g h : BoundedProfile) (b : Space d → ℂ),
    Moments b → ContDiff ℝ n (fun z => ∫ k, value L K g h b z k) := by
  induction n with
  | zero =>
    intro g h b hb; change ContDiff ℝ 0 _; rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun z => (derivative L K g h hb z).1.continuousAt)
  | succ n ih =>
    intro g h b hb
    change ContDiff ℝ ((n : ℕ∞ω) + 1) _
    apply contDiff_succ_iff_fderiv_apply.mpr
    refine ⟨fun z => (derivative L K g h hb z).1.differentiableAt,by simp,fun y => ?_⟩
    have H₁ := ih g.diff h (fun k => L.factor y k * b k) (L.factor_moments y hb)
    have H₂ := ih g h.diff (fun k => K.factor y k * b k) (K.factor_moments y hb)
    have eq : (fun z => fderiv ℝ (fun w => ∫ k, value L K g h b w k) z y) =
        (fun z => (∫ k, value L K g.diff h (fun k => L.factor y k * b k) z k) +
                  (∫ k, value L K g h.diff (fun k => K.factor y k * b k) z k)) := by
      funext z
      obtain ⟨hd,hi⟩ := derivative L K g h hb z
      rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]
      have intVal (g h : BoundedProfile) (b : Space d → ℂ) (hb : Moments b) : Integrable (value L K g h b z) := by
        obtain ⟨C,_,H⟩ := value_bound L K g h b
        exact (hb.integrable.norm.const_mul C).mono' (value_meas _ _ _ _ hb _) (.of_forall fun k => H _ _)
      rw [← integral_add (intVal _ _ _ (L.factor_moments y hb)) (intVal _ _ _ (K.factor_moments y hb))]
      apply integral_congr_ae; filter_upwards with k
      simp only [slope,add_apply,ContinuousLinearMap.smulRight_apply,Complex.real_smul,value,Frequencies.factor]
      ring
    rw [eq]; exact H₁.add H₂



def expLine (c : ℂ) (t : ℝ) := Complex.exp (c * t)

theorem expLine_deriv (c : ℂ) (n : ℕ) : iteratedDeriv n (expLine c) = fun t => c^n * expLine c t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have H := ((Complex.hasDerivAt_exp (c*(t:ℂ))).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul c)).comp_ofReal
    have h : HasDerivAt (expLine c) (expLine c t * c) t := by simpa [expLine] using! H
    rw [(h.const_mul (c^n)).deriv,pow_succ]; ring

theorem expLine_smooth (c : ℂ) : ContDiff ℝ ∞ (expLine c) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ))))

def oscillation : BoundedProfile where
  val := expLine Complex.I
  smooth := expLine_smooth _
  bounds n := ⟨1,zero_le_one,fun t => by simp [expLine_deriv,expLine,Complex.norm_exp_I_mul_ofReal]⟩

def heatProfile (t : ℝ) : ℂ := (Real.smoothTransition (t+1) : ℂ) * expLine (-1) t

theorem heatProfile_nonneg {t : ℝ} (ht : 0 ≤ t) : heatProfile t = Real.exp (-t) := by
  simp [heatProfile,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t+1),expLine,Complex.ofReal_exp]

theorem heatProfile_smooth : ContDiff ℝ ∞ heatProfile := by
  have H : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t+1)) := Real.smoothTransition.contDiff.comp (contDiff_id.add (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ))))
  exact (Complex.ofRealCLM.contDiff.comp H).mul (expLine_smooth _)

def heat : BoundedProfile where
  val := heatProfile
  smooth := heatProfile_smooth
  bounds n := by
    have hc := (contDiff_iff_iteratedDeriv.mp heatProfile_smooth).1 n le_top
    obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-1 : ℝ)) (b:=0)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 1 B,(zero_le_one.trans (le_max_left _ _)),fun t => ?_⟩
    by_cases h₁ : t < -1
    · have h : heatProfile =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℂ)) := by
        filter_upwards [gt_mem_nhds h₁] with u hu
        simp [heatProfile,Real.smoothTransition.zero_of_nonpos (by linarith : u+1 ≤ 0)]
      rw [h.iteratedDeriv_eq n]; simp
    by_cases h₂ : 0 < t
    · have h : heatProfile =ᶠ[𝓝 t] expLine (-1) := by
        filter_upwards [lt_mem_nhds h₂] with u hu
        simp [heatProfile,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u+1)]
      rw [h.iteratedDeriv_eq n,expLine_deriv]
      apply le_trans _ (le_max_left _ _)
      simp [expLine,Complex.norm_exp,Real.exp_le_one_iff,h₂.le]
    · exact (hB t ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩).trans (le_max_right _ _)

def timeRate (ν : ℝ) : Frequencies d where
  form k := (ν * (2 * π)^2 * ‖k‖^2) • ContinuousLinearMap.fst ℝ ℝ (Space d)
  continuous := by fun_prop
  bound := by
    use ‖ν * (2 * π)^2‖; refine ⟨norm_nonneg _,fun k => ?_⟩
    rw [norm_smul,norm_mul,Real.norm_of_nonneg (sq_nonneg ‖k‖)]
    calc
      _ ≤ ‖ν * (2 * π)^2‖ * ‖k‖^2 * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ (Space d)) (by positivity)
      _ ≤ _ := by unfold control; nlinarith [norm_nonneg (ν*(2*π)^2)]

def spatialPhase (d : ℕ) : Frequencies d where
  form k := (2 * π) • (innerSL ℝ k).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))
  continuous := by fun_prop
  bound := by
    use 2 * π; refine ⟨by positivity,fun k => ?_⟩
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ((innerSL ℝ k).opNorm_comp_le _).trans
    rw [innerSL_apply_norm]
    have h := ContinuousLinearMap.norm_snd_le ℝ ℝ (Space d)
    calc
      _ ≤ ‖k‖ * 1 := mul_le_mul_of_nonneg_left h (norm_nonneg k)
      _ ≤ _ := by unfold control; nlinarith [sq_nonneg (‖k‖-1)]

theorem spectrum_moments (b : Spectrum d) (i : Fin d) : Moments (b.val i) := by
  refine ⟨(Lp.memLp (b.val i)).1,fun n => ?_⟩
  have H := (moment_integrable b i 0).add (moment_integrable b i (2*n))
  apply (H.const_mul ((2:ℝ)^n)).mono' (((show Continuous (control (d:=d)) by unfold control; fun_prop).pow n).aestronglyMeasurable.mul (Lp.memLp _).1.norm)
  filter_upwards with k
  change ‖control k ^ n * ‖b.val i k‖‖ ≤ 2 ^ n * (‖k‖ ^ 0 * ‖b.val i k‖ + ‖k‖^(2*n) * ‖b.val i k‖)
  have hc : 0 ≤ control k := by unfold control; positivity
  rw [Real.norm_of_nonneg (by positivity),pow_zero,one_mul]
  have bound : control k ^ n ≤ 2 ^ n * (1 + ‖k‖ ^ (2*n)) := by
    by_cases hh : ‖k‖ ≤ 1
    · have hq : control k ≤ 2 := by unfold control; nlinarith [mul_self_le_mul_self (norm_nonneg k) hh]
      exact (pow_le_pow_left₀ hc hq _).trans (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg k) (2*n)]))
    · have hq : control k ≤ 2 * ‖k‖^2 := by unfold control; nlinarith [sq_nonneg (‖k‖-1)]
      apply (pow_le_pow_left₀ hc hq _).trans
      rw [mul_pow,← pow_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ 2^n * (1+‖k‖^(2*n)) * ‖b.val i k‖ := mul_le_mul_of_nonneg_right bound (norm_nonneg _)
    _ = _ := by ring


/-- The extension is defined for negative times as well as positive ones. -/
def heatExtension (ν : ℝ) (b : Space d → ℂ) (z : Z d) : ℂ :=
  ∫ k, value (timeRate ν) (spatialPhase d) heat oscillation b z k

theorem heatExtension_smooth (ν : ℝ) (b : Space d → ℂ) (hb : Moments b) : ContDiff ℝ ∞ (heatExtension ν b) := by
  apply contDiff_infty.mpr
  intro n
  exact synthesis_smooth_nat n (timeRate ν) (spatialPhase d) heat oscillation b hb

def heatIntegral (ν : ℝ) (b : Space d → ℂ) (z : Z d) : ℂ :=
  ∫ k, (Real.exp (-(ν*(2*π)^2*‖k‖^2)*z.1) : ℂ) * Complex.exp (Complex.I * (2*π*inner ℝ k z.2 : ℝ)) * b k

private theorem timeRate_apply (ν : ℝ) (k : Space d) (z : Z d) :
    (timeRate ν).form k z = (ν*(2*π)^2*‖k‖^2) * z.1 := rfl
private theorem spatialPhase_apply (k : Space d) (z : Z d) :
    (spatialPhase d).form k z = (2*π)*inner ℝ k z.2 := rfl

theorem heat_factor (ν : ℝ) (hν : 0 ≤ ν) (b : Space d → ℂ) (z : Z d) (hz : 0 ≤ z.1) (k : Space d) :
    value (timeRate ν) (spatialPhase d) heat oscillation b z k =
    (Real.exp (-(ν*(2*π)^2*‖k‖^2)*z.1) : ℂ) * Complex.exp (Complex.I * (2*π*inner ℝ k z.2 : ℝ)) * b k := by
  rw [value,timeRate_apply,spatialPhase_apply]
  have ha : 0 ≤ ν*(2*π)^2*‖k‖^2 := by positivity
  have hh : heat.val ((ν*(2*π)^2*‖k‖^2)*z.1) = _ := heatProfile_nonneg (mul_nonneg ha hz)
  rw [hh,neg_mul]
  rfl

theorem heatExtension_forward (ν : ℝ) (hν : 0 ≤ ν) (b : Space d → ℂ) (z : Z d) (hz : 0 ≤ z.1) :
    heatIntegral ν b z = heatExtension ν b z :=
  integral_congr_ae (Filter.Eventually.of_forall (fun k => (heat_factor ν hν b z hz k).symm))

/-- Smooth heat reconstruction in space and time, including the initial plane at t=0. -/
theorem heat_smooth (ν : ℝ) (hν : 0 ≤ ν) (b : Spectrum d) (i : Fin d) :
    ContDiffOn ℝ ∞ (heatIntegral ν (b.val i)) {z | 0 ≤ z.1} :=
  (heatExtension_smooth ν _ (spectrum_moments b i)).contDiffOn.congr (heatExtension_forward ν hν _)

#print axioms heat_smooth

end
end AttackOnStokes.Bridges.EuclideanHeat
