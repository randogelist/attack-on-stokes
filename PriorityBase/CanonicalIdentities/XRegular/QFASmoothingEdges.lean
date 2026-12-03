import XRegular.QFAFourierHeatEdges
import XRegular.QFAClosureEdges
import PriorityIdentities.FouriermanSpatialRegularity
import PriorityIdentities.FouriermanStrongEvolution

/-! S01/S02/S03 receiving edges. The actual weighted Fourier slices
are furnished by the native heat estimates; positive-time continuity
and the exact nonlinear lagged readout remain explicit analytic
obligations. No contraction-ball uniqueness or classical front is
assumed to manufacture the native Fourier solution. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open Mejor.Fourierman
open scoped FourierTransform ENNReal Interval Topology

noncomputable section

/-- Canonical L¹ amplitude of the original physical L² trajectory.
At positive times the representative is supplied by S01's heat and
Fubini construction. Off the positive window this is set to zero. -/
def nativeFourierAmplitude {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (t : ℝ) : FourierL1 :=
  if ht : t ∈ Ioc 0 w.duration then
    (native_mild_spectrum_L1 w ht).1.toL1 _ else 0

theorem nativeFourierAmplitude_ae {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    {t : ℝ} (ht : t ∈ Ioc 0 w.duration) :
    ⇑(nativeFourierAmplitude w t) =ᵐ[volume]
      realVelocityFourier (vel w t) := by
  rw [nativeFourierAmplitude,dif_pos ht]
  exact (native_mild_spectrum_L1 w ht).1.coeFn_toL1

/-- Still-open part of S01: continuity in the actual L¹ norm, not
merely pointwise continuity of a representative or boundedness. -/
def S01Continuity : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma) (w : H1MildWindow hν d),
    ContinuousOn (nativeFourierAmplitude w) (Ioc 0 w.duration)

/-- The native weighted path is built from its exact slices. The
quarter-power estimate needs no new bound hypothesis. -/
theorem native_weighted_path_of_continuity {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    (hc : ContinuousOn (nativeFourierAmplitude w) (Ioc 0 w.duration)) :
    ∃ U : FouriermanPath w.duration FourierL1,
      ∀ t : Ioc (0 : ℝ) w.duration,
        fouriermanUnweight U t.val = nativeFourierAmplitude w t.val := by
  obtain ⟨B,hB,bound⟩ := native_mild_weighted_L1_bound w
  let V (t : Ioc (0 : ℝ) w.duration) :=
    t.val^(1/4 : ℝ) • nativeFourierAmplitude w t.val
  have hc' : Continuous (fun t : Ioc (0 : ℝ) w.duration =>
      nativeFourierAmplitude w t.val) :=
    continuousOn_iff_continuous_restrict.mp hc
  have hV : Continuous V := by
    exact (continuous_subtype_val.rpow_const (fun t => Or.inl t.property.1.ne')).smul hc'
  have hnorm (t : Ioc (0 : ℝ) w.duration) : ‖V t‖ ≤ B := by
    rw [show V t = t.val^(1/4 : ℝ) • nativeFourierAmplitude w t.val from rfl,
      norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg t.property.1.le _),
      L1.norm_eq_integral_norm]
    have he := integral_congr_ae ((nativeFourierAmplitude_ae w t.property).fun_comp norm)
    rw [he]
    exact (bound t.val t.property).2
  let U := BoundedContinuousFunction.ofNormedAddCommGroup V hV B hnorm
  refine ⟨U,fun t => ?_⟩
  rw [fouriermanUnweight,dif_pos t.property]
  change t.val^(-(1/4) : ℝ) •
    (t.val^(1/4 : ℝ) • nativeFourierAmplitude w t.val) =
      nativeFourierAmplitude w t.val
  rw [smul_smul,← Real.rpow_add t.property.1,neg_add_cancel,Real.rpow_zero,one_smul]

/-- S01 outputs the exact free and nonlinear amplitudes on the same
native physical window. These fields are data, not a proof of S02. -/
structure NativeFourierWindow {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) where
  A : FouriermanPath w.duration FourierL1
  U : FouriermanPath w.duration FourierL1
  free : ∀ t : Ioc (0 : ℝ) w.duration, ⇑(A t) =ᵐ[volume] fun ξ =>
    t.val^(1/4 : ℝ) • (Real.exp (-(ν*t.val*‖qfaWave ξ‖^2)) •
      realVelocityFourier (d.val 0) ξ)
  match_native : ∀ t : Ioc (0 : ℝ) w.duration,
    fouriermanUnweight U t.val = nativeFourierAmplitude w t.val

theorem edge_S01_of_continuity {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d)
    (hc : ContinuousOn (nativeFourierAmplitude w) (Ioc 0 w.duration)) :
    Nonempty (NativeFourierWindow w) := by
  obtain ⟨A,hA⟩ := native_fourierman_free_path (h := w.duration) hν d
  obtain ⟨U,hU⟩ := native_weighted_path_of_continuity w hc
  exact ⟨⟨A,U,hA,hU⟩⟩

/-- S02 remaining convolution obligation. The native projected
physical forcing is represented by one jointly measurable L² family.
At each positive prefix, its actual heat-damped frequency integral
must equal the Fourierman elapsed convolution. This is weaker than
assuming any smoothness and does not postulate the fixed point itself. -/
def NativeLaggedReadout {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    {w : H1MildWindow hν d} (W : NativeFourierWindow w) : Prop :=
  ∃ f : ℝ × Space → ComplexVector, Measurable f ∧
    MemLp f 2 ((volume.restrict (Ioc 0 w.duration)).prod volume) ∧
    (∀ᵐ s ∂volume.restrict (Ioc 0 w.duration),
      (fun ξ => f (s,ξ)) =ᵐ[volume] realVelocityFourier
        (LerayMultiplier.realLeray (restartConvection w.path w.path s))) ∧
    ∀ t : Ioc (0 : ℝ) w.duration,
      ⇑(∫ r in (0 : ℝ)..t.val,
        fouriermanLaggedConvection volume qfaWave qfaWave_measurable hν t.val
          (fouriermanUnweight W.U) (fouriermanUnweight W.U) r) =ᵐ[volume]
        fun ξ => ∫ r in (0 : ℝ)..t.val, wholeSpaceHeatFactor ν (t.val-r) ξ • f (r,ξ)

theorem free_unweighted_ae {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    {w : H1MildWindow hν d} (W : NativeFourierWindow w)
    (t : Ioc (0 : ℝ) w.duration) :
    ⇑(fouriermanUnweight W.A t.val) =ᵐ[volume] fun ξ =>
      wholeSpaceHeatFactor ν t.val ξ • realVelocityFourier (d.val 0) ξ := by
  rw [fouriermanUnweight,dif_pos t.property]
  filter_upwards [Lp.coeFn_smul (t.val^(-(1/4) : ℝ)) (W.A t),W.free t] with ξ h₁ h₂
  rw [h₁,h₂,smul_smul,← Real.rpow_add t.property.1,neg_add_cancel,
    Real.rpow_zero,one_smul,native_heat_eq_wave]

/-- Receiving S02 edge: the native vector Duhamel identity and
matched lagged forcing imply the exact existing Fourierman fixed point.
No auxiliary Picard solution or contraction radius appears here. -/
theorem edge_S02_fixed_point {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    {w : H1MildWindow hν d} (W : NativeFourierWindow w)
    (matchLag : NativeLaggedReadout W) :
    W.U = W.A - fouriermanPathDuhamel volume qfaWave qfaWave_measurable
      hν w.duration_pos.le W.U W.U := by
  obtain ⟨f,hm,hf,hrep,hLag⟩ := matchLag
  apply (fourierman_mild_iff_elapsed volume qfaWave qfaWave_measurable
    hν w.duration_pos.le W.A W.U).2
  intro t
  let D := ∫ r in (0 : ℝ)..t.val,
    fouriermanLaggedConvection volume qfaWave qfaWave_measurable hν t.val
      (fouriermanUnweight W.U) (fouriermanUnweight W.U) r
  apply Lp.ext
  have hU : ⇑(fouriermanUnweight W.U t.val) =ᵐ[volume]
      realVelocityFourier (vel w t.val) := by
    rw [W.match_native t]
    exact nativeFourierAmplitude_ae w t.property
  have hnative := mild_spectrum_duhamel_ae w t.property hm hf hrep
  filter_upwards [hU,hnative,free_unweighted_ae W t,hLag t,
    Lp.coeFn_sub (fouriermanUnweight W.A t.val) D] with ξ hu hn ha hd hsub
  change _ = (fouriermanUnweight W.A t.val-D) ξ
  rw [hu,hn,hsub,Pi.sub_apply,ha,hd]

/-- S03a, every spatial Wiener moment on a positive closed slab
follows from the already existing Fourierman smoothing theorem. -/
theorem native_fourierman_moments {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} {w : H1MildWindow hν d}
    (W : NativeFourierWindow w) (matchLag : NativeLaggedReadout W)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (hah : a ≤ w.duration) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a w.duration,
      Integrable (fun ξ : Space => fouriermanWienerWeight qfaWave n ξ *
        ‖fouriermanUnweight W.U t ξ‖) volume ∧
      (∫ ξ : Space, fouriermanWienerWeight qfaWave n ξ *
        ‖fouriermanUnweight W.U t ξ‖) ≤ B := by
  exact fourierman_mild_wiener_moments volume qfaWave qfaWave_measurable
    qfaWave_subadd hν w.duration_pos.le
    (realVelocityFourier (d.val 0)) W.A W.U W.free
    (edge_S02_fixed_point W matchLag) n ha hah

/-- Spatial smoothness is an existing endpoint. It is not substituted
for the stronger joint space-time smoothness required by the root. -/
theorem native_fourierman_spatial_smooth {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} {w : H1MildWindow hν d}
    (W : NativeFourierWindow w) (matchLag : NativeLaggedReadout W)
    (t : Ioc (0 : ℝ) w.duration) :
    ContDiff ℝ ∞ (𝓕⁻ (⇑(fouriermanUnweight W.U t.val) : Space → ComplexVector)) := by
  exact fourierman_euclidean_spatial_smooth hν w.duration_pos.le
    (realVelocityFourier (d.val 0)) W.A W.U W.free
    (edge_S02_fixed_point W matchLag) t

theorem native_fourierman_pressure_spatial_smooth {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} {w : H1MildWindow hν d}
    (W : NativeFourierWindow w) (matchLag : NativeLaggedReadout W)
    (t : Ioc (0 : ℝ) w.duration) :
    let F := fouriermanUnweight W.U t.val
    let P := fouriermanPressureAmplitude volume qfaWave F F
    ContDiff ℝ ∞ (fun x : Space => 𝓕⁻ P x - 𝓕⁻ P 0) := by
  exact fourierman_euclidean_pressure_spatial_smooth hν w.duration_pos.le
    (realVelocityFourier (d.val 0)) W.A W.U W.free
    (edge_S02_fixed_point W matchLag) t

/-- Actual first time derivative in unweighted L¹. All higher time
orders and the real joint physical readout are separate S03b work. -/
theorem native_fourierman_time_rate {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} {w : H1MildWindow hν d}
    (W : NativeFourierWindow w) (matchLag : NativeLaggedReadout W) :
    let F := fouriermanUnweight W.U
    ∃ Z D : ℝ → FourierL1, ContinuousOn Z (Ioc 0 w.duration) ∧
      ContinuousOn D (Ioc 0 w.duration) ∧
      (∀ t ∈ Ioc 0 w.duration,
        (⇑(Z t) =ᵐ[volume] fun ξ => (-(ν*‖qfaWave ξ‖^2)) • F t ξ) ∧
        (⇑(D t) =ᵐ[volume] fouriermanBareConvection volume qfaWave (F t) (F t))) ∧
      ∀ t ∈ Ioo 0 w.duration, HasDerivAt F (Z t-D t) t := by
  exact fourierman_mild_strong_evolution volume qfaWave qfaWave_measurable
    qfaWave_subadd hν w.duration_pos.le
    (realVelocityFourier (d.val 0)) W.A W.U W.free
    (edge_S02_fixed_point W matchLag)

end
end AttackOnStokes.QFAEquivalence3.BottomUp
