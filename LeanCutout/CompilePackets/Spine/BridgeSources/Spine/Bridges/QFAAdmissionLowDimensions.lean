import Spine.Bridges.QFAAdmissionGradient

/-! # O1/M2: sharp Euclidean critical admission in dimensions three and four

Use the native physical energy envelope (QFA.Energy), the existing
Cauchy--Schwarz spectral_half estimate, and the exact dimensional
Plancherel adapter. In dimension three the time average of the squared
critical charge is bounded by ||a||_2^4/(4 nu T). In dimension four the
first-derivative dissipation directly bounds the critical charge.
The operator is the supremum of essential infima over the original
Leray--Hopf witnesses, not a selected trajectory.

The theorem statements have no external analytic premise beyond the
native energy-path type and positive constants. This is proof-source
preparation; matching native build and final certification are pending.
Planar all-data decay and supercritical admission remain separate.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionLowDimensions

open MeasureTheory Set Filter
open scoped ENNReal Topology Interval
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open QFAAdmissionO1 QFAAdmissionGradient

noncomputable section

/-- Spatial interpolation for the exact extended Fourier moments.
The derivative moment is finite at almost every physical energy time. -/
theorem wholeSq_one_sq_le (d : ℕ) (u : Field (euclidean d))
    (hfinite : wholeSq d 2 u < ⊤) :
    (wholeSq d 1 u)^2 ≤ wholeSq d 0 u * wholeSq d 2 u := by
  let f : CL2 d := wholeFourier d u
  let g : Vec d → ℝ := fun ξ => radius ξ * ‖f ξ‖
  have hr : Continuous (radius (d:=d)) := by unfold radius; fun_prop
  have hm : AEStronglyMeasurable g volume :=
    hr.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).norm
  have hf : MemLp f 2 volume := Lp.memLp f
  have h0i : Integrable (fun ξ : Vec d => ‖f ξ‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp hf
  have h2i : Integrable (fun ξ : Vec d => (g ξ)^2) volume := by
    refine ⟨by simpa only [pow_two] using hm.mul hm, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have eq : (∫⁻ ξ : Vec d, ENNReal.ofReal ‖(g ξ)^2‖) = wholeSq d 2 u := by
      unfold wholeSq
      apply lintegral_congr
      intro ξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [g, f, radius, mul_pow]
    rw [eq]
    exact hfinite
  have hg : MemLp g 2 volume := (memLp_two_iff_integrable_sq hm).mpr h2i
  have hn (ξ : Vec d) : 0 ≤ radius ξ * ‖f ξ‖^2 :=
    mul_nonneg (radius_nonneg ξ) (sq_nonneg _)
  have h1i : Integrable (fun ξ : Vec d => radius ξ * ‖f ξ‖^2) volume := by
    apply (h0i.add h2i).mono'
    · simpa only [g, pow_two, mul_assoc] using hm.mul (Lp.aestronglyMeasurable f).norm
    · filter_upwards with ξ
      rw [Real.norm_of_nonneg (hn ξ)]
      change radius ξ * ‖f ξ‖^2 ≤ ‖f ξ‖^2 + (g ξ)^2
      have h : 0 ≤ (‖f ξ‖ - g ξ)^2 := sq_nonneg _
      have h' : radius ξ * ‖f ξ‖^2 = ‖f ξ‖ * g ξ := by dsimp [g]; ring
      rw [h']
      nlinarith only [h, sq_nonneg (‖f ξ‖), sq_nonneg (g ξ)]
  have e0 : wholeSq d 0 u = ENNReal.ofReal (∫ ξ : Vec d, ‖f ξ‖^2) := by
    unfold wholeSq
    simp only [pow_zero, one_mul]
    exact (ofReal_integral_eq_lintegral_ofReal h0i (.of_forall fun _ => sq_nonneg _)).symm
  have e1 : wholeSq d 1 u = ENNReal.ofReal (∫ ξ : Vec d, radius ξ * ‖f ξ‖^2) := by
    unfold wholeSq
    simp only [pow_one]
    exact (ofReal_integral_eq_lintegral_ofReal h1i (.of_forall hn)).symm
  have e2 : wholeSq d 2 u = ENNReal.ofReal (∫ ξ : Vec d, (g ξ)^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal h2i (.of_forall fun _ => sq_nonneg _)]
    unfold wholeSq
    apply lintegral_congr
    intro ξ
    simp only [g, f, radius, mul_pow]
  rw [e0, e1, e2,
    ← ENNReal.ofReal_pow (integral_nonneg hn) 2,
    ← ENNReal.ofReal_mul (integral_nonneg (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (D3_QFB.Admission.spectral_half radius f
    radius_nonneg hf hg)

/-- The native energy envelope retains the factor 1/4 rather than spending
the entire initial kinetic budget at every time. -/
private theorem envelope_dominates (d : ℕ) {ν : ℝ} {a : Field (euclidean d)}
    (p : LHPath (euclidean d) ν a) {t : ℝ} (ht : 0 ≤ t) :
    ‖p.1 t‖^2 ≤ QFA.Energy.envelope ‖a‖ ν (dissip (euclidean d) p.2.grad) t := by
  unfold QFA.Energy.envelope
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  linarith only [p.2.energy t ht]

/-- Sharp time-integrated squared critical charge on the same weak path. -/
theorem squared_charge_budget (d : ℕ) {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {a : Field (euclidean d)} (p : LHPath (euclidean d) ν a) :
    (∫⁻ t in Ioo (0:ℝ) T, (wholeSq d 1 (p.1 t))^2) ≤
      ENNReal.ofReal (‖a‖^4 / (4*ν)) := by
  let S := euclidean d
  let D := dissip S p.2.grad
  let F := QFA.Energy.envelope ‖a‖ ν D
  have hn (t : ℝ) : 0 ≤ D t :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hi : IntervalIntegrable D volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (p.2.finiteDissipation T hT.le)
  have hp := QFA.Energy.envelope_product_intervalIntegrable (M := ‖a‖) (ν := ν) hi
  have prod : IntegrableOn (fun t => F t * D t) (Ioo 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 hp).mono_set Ioo_subset_Icc_self
  have hF (t : ℝ) (ht : 0 ≤ t) : ‖p.1 t‖^2 ≤ F t :=
    envelope_dominates d p ht
  have cal := (gradientCalibration d ν a p).filter_mono
    (ae_mono (Measure.restrict_mono (fun _ ht => ht.1.le) le_rfl))
  have eq := QFA.Energy.envelope_product_integral (M := ‖a‖) hν.ne' hi
  rw [intervalIntegral.integral_of_le hT.le] at eq
  have eq' : (∫ t in Ioo 0 T, F t * D t) = (‖a‖^4 - (F T)^2) / (4*ν) := by
    simpa only [MeasureTheory.integral, restrict_Ioo_eq_restrict_Ioc] using eq
  have nonneg : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), 0 ≤ F t * D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg ((sq_nonneg _).trans (hF t ht.1.le)) (hn t)
  calc
    _ ≤ ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (F t * D t) := by
      apply lintegral_mono_ae
      filter_upwards [cal, ae_restrict_mem measurableSet_Ioo] with t hc ht
      calc
        (wholeSq d 1 (p.1 t))^2 ≤ wholeSq d 0 (p.1 t) * wholeSq d 2 (p.1 t) :=
          wholeSq_one_sq_le d _ (hc.trans_lt ENNReal.ofReal_lt_top)
        _ ≤ ENNReal.ofReal (F t * D t) := by
          rw [wholeSq_zero, ENNReal.ofReal_mul ((sq_nonneg _).trans (hF t ht.1.le))]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hF t ht.1.le)) hc
    _ = ENNReal.ofReal ((‖a‖^4 - (F T)^2) / (4*ν)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal prod nonneg, eq']
    _ ≤ ENNReal.ofReal (‖a‖^4/(4*ν)) := by
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity))

/-- Uniform squared averages bound the supremum of essential infima of
the original charge. This explicitly handles the order of quantifiers. -/
theorem Q_le_of_square_mean {d : ℕ} (W : Field (euclidean d) → ℝ≥0∞)
    {ν T : ℝ} {a : Field (euclidean d)} {B : ℝ≥0∞} (hT : 0 < T)
    (budget : ∀ p : LHPath (euclidean d) ν a,
      (∫⁻ t in Ioo (0:ℝ) T, (W (p.1 t))^2) ≤ B^2 * ENNReal.ofReal T) :
    Q (euclidean d) W ν T a ≤ B := by
  have hs : Q (euclidean d) (fun b => (W b)^2) ν T a ≤ B^2 :=
    Q_le_of_mean (euclidean d) (fun b => (W b)^2) hT budget
  unfold Q
  apply iSup_le
  intro p
  let μ := volume.restrict (Ioo (0:ℝ) T)
  let e := essInf (fun t => W (p.1 t)) μ
  change e ≤ B
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  have he : ∀ᵐ t ∂μ, e ≤ W (p.1 t) := ae_essInf_le
  have hpow : e^2 ≤ essInf (fun t => (W (p.1 t))^2) μ :=
    le_essInf_of_ae_le _ (he.mono fun _ ht => pow_le_pow_left' ht 2)
  exact hpow.trans ((le_iSup (fun q : LHPath (euclidean d) ν a =>
    essInf (fun t => (W (q.1 t))^2) μ) p).trans hs)

/-- Native uniform QFA3 bound with the sharp energy-envelope constant. -/
theorem QFA3_OPERATOR {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (a : Field (euclidean 3)) :
    Q (euclidean 3) (wholeSq 3 1) ν T a ≤
      ENNReal.ofReal (Real.sqrt (‖a‖^4/(4*ν*T))) := by
  apply Q_le_of_square_mean (wholeSq 3 1) hT
  intro p
  refine (squared_charge_budget 3 hν hT p).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (by positivity),
    ← ENNReal.ofReal_mul' hT.le]
  congr 1
  field_simp [hν.ne', hT.ne']

theorem QFA3_GGH_DIMENSIONAL_ADMISSION {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    HilbertAdmission (euclidean 3) (wholeSq 3 1) D ν := by
  intro a _
  let T : ℝ := 4*D^4*‖a‖^4/ν^5 + 1
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, (QFA3_OPERATOR hν hT a).trans_lt ?_⟩
  unfold criticalThreshold
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  have hsq : ‖a‖^4/(4*ν*T) < ((ν/(2*D))^2)^2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 4*ν*T)).mpr
    have eq : ((ν/(2*D))^2)^2*(4*ν*T) = ‖a‖^4 + ν^5/(4*D^4) := by
      dsimp [T]
      field_simp [hD.ne', hν.ne'] <;> ring
    rw [eq]
    exact lt_add_of_pos_right _ (by positivity)
  by_contra! h
  have h' := pow_le_pow_left₀ (sq_nonneg (ν/(2*D))) h 2
  rw [Real.sq_sqrt (by positivity)] at h'
  exact (not_lt_of_ge h') hsq

/-- The two energy/subcritical dimensional cases of O1. -/
theorem QFA34_GGH_DIMENSIONAL_ADMISSION (d : ℕ) (hd : d = 3 ∨ d = 4)
    {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    HilbertAdmission (euclidean d) (wholeSq d (d-2)) D ν := by
  rcases hd with rfl | rfl
  · exact QFA3_GGH_DIMENSIONAL_ADMISSION hD hν
  · exact QFA4_GGH_DIMENSIONAL_ADMISSION hD hν

#check @wholeSq_one_sq_le
#check @squared_charge_budget
#check @Q_le_of_square_mean
#check @QFA3_OPERATOR
#check @QFA34_GGH_DIMENSIONAL_ADMISSION

end
end AttackOnStokes.Bridges.QFAAdmissionLowDimensions
