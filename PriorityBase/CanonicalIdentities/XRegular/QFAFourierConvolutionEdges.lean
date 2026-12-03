import XRegular.QFAFourierContinuityEdges
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! S02 receiving construction. Reduce the remaining exact native
Fourierman readout to a spatial convolution identity at positive
slices. The L¹ Bochner/Fubini passage is a separate actual proof,
using bounded set-integral maps on L¹. No assertion of the spatial
product identity is hidden in this adapter. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open Mejor.Fourierman
open scoped FourierTransform ENNReal Interval Topology

noncomputable section

/-- An integrable L¹-valued time family with one jointly integrable
representative has the expected almost-everywhere Bochner integral.
Use the actual bounded L¹ restriction map and Bochner integral CLM,
rather than point evaluation on equivalence classes. -/
theorem coe_integral_L1_family
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [SigmaFinite ν]
    {F : X → Lp E 1 ν} {f : X × Y → E}
    (hF : Integrable F μ) (hf : Integrable f (μ.prod ν))
    (hrep : ∀ᵐ t ∂μ, (fun y => f (t,y)) =ᵐ[ν] F t) :
    ⇑(∫ t, F t ∂μ) =ᵐ[ν] fun y => ∫ t, f (t,y) ∂μ := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ _
    exact (L1.integrable_coeFn _).integrableOn
  · intro s _ _
    exact hf.integral_prod_right.integrableOn
  intro s hsm hs
  let R := LpToLpRestrictCLM Y E ℝ ν 1 s
  let L : Lp E 1 ν →L[ℝ] E :=
    (L1.integralCLM (μ := ν.restrict s)).comp R
  have eval (g : Lp E 1 ν) : L g = ∫ y in s, g y ∂ν := by
    change L1.integralCLM (R g) = _
    rw [← L1.integral_eq,L1.integral_eq_integral]
    exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s g)
  have hi : Integrable f (μ.prod (ν.restrict s)) :=
    hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_integral_swap (f := fun t y => f (t,y)) hi,
    ← eval,← L.integral_comp_comm hF]
  apply integral_congr_ae
  filter_upwards [hrep] with t ht
  rw [eval,integral_congr_ae (ae_restrict_of_ae ht)]

/-- The remaining S02 spatial identity is at the actual native
positive slice. It identifies the unheated projected convection,
not the full time-integrated equation or any smoothness property. -/
def NativeSpatialConvolution {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    {w : H1MildWindow hν d} (W : NativeFourierWindow w) : Prop :=
  ∀ s ∈ Ioc (0 : ℝ) w.duration,
    ⇑(realVelocityFourier
      (LerayMultiplier.realLeray (restartConvection w.path w.path s))) =ᵐ[volume]
        fouriermanBareConvection volume qfaWave (fouriermanUnweight W.U s)
          (fouriermanUnweight W.U s)

/-- This can also be expressed without dependence on the choice of a
bounded continuous weighted path. The slice is canonical. -/
def NativeSpatialConvolution3 : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma) (w : H1MildWindow hν d),
    ∀ s ∈ Ioc (0 : ℝ) w.duration,
      ⇑(realVelocityFourier
        (LerayMultiplier.realLeray (restartConvection w.path w.path s))) =ᵐ[volume]
          fouriermanBareConvection volume qfaWave (nativeFourierAmplitude w s)
            (nativeFourierAmplitude w s)

theorem spatial_convolution_of_native {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} {w : H1MildWindow hν d}
    (W : NativeFourierWindow w) (h : NativeSpatialConvolution3) :
    NativeSpatialConvolution W := by
  intro s hs
  rw [W.match_native ⟨s,hs⟩]
  exact h ν hν d w s hs

/-- The actual lagged Fourierman convolution is the heat damping of
its bare projected convolution. This is simply the native Fourier
symbol and extraction of a constant factor from the spatial integral. -/
theorem native_lagged_from_spatial {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} {w : H1MildWindow hν d}
    (W : NativeFourierWindow w) (h : NativeSpatialConvolution W)
    {s t : ℝ} (hs : s ∈ Ioc 0 w.duration) (hst : s < t) :
    ⇑(fouriermanLaggedConvection volume qfaWave qfaWave_measurable hν t
        (fouriermanUnweight W.U) (fouriermanUnweight W.U) s) =ᵐ[volume]
      fun ξ => wholeSpaceHeatFactor ν (t-s) ξ •
        realVelocityFourier
          (LerayMultiplier.realLeray (restartConvection w.path w.path s)) ξ := by
  rw [fouriermanLaggedConvection,dif_pos hst]
  filter_upwards [fourierman_heatL1Bilinear_ae volume qfaWave qfaWave_measurable
    (ν*(t-s)) (mul_pos hν (sub_pos.mpr hst))
    (fouriermanUnweight W.U s) (fouriermanUnweight W.U s),h s hs] with ξ he hb
  rw [he,hb,fouriermanProjectedHeatConvolution,integral_smul]
  rw [native_heat_eq_wave,fouriermanBareConvection] <;> congr 2 <;> ring

/-- The time-integral part of S02 follows from the per-slice spatial
convolution identity, the existing elapsed Fourierman integrability,
the actual joint native forcing, and the L¹ Fubini adapter above.
One joint forcing witness is used for every prefix. -/
theorem edge_S02_readout_of_spatial {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} {w : H1MildWindow hν d}
    (W : NativeFourierWindow w) (h : NativeSpatialConvolution W) :
    NativeLaggedReadout W := by
  obtain ⟨f,hm,hf,hrep⟩ := exists_restart_forcing_fourier w.path
  have rep : ∀ᵐ s ∂volume.restrict (Ioc 0 w.duration),
      (fun ξ => f (s,ξ)) =ᵐ[volume]
        realVelocityFourier (LerayMultiplier.realLeray (restartConvection w.path w.path s)) :=
    hrep
  refine ⟨f,hm,hf,rep,?_⟩
  intro t
  let μ : Measure ℝ := volume.restrict (Ioc 0 t.val)
  let K := fun z : ℝ × Space => wholeSpaceHeatFactor ν (t.val-z.1) z.2 • f z
  let J := fouriermanLaggedConvection volume qfaWave qfaWave_measurable hν t.val
    (fouriermanUnweight W.U) (fouriermanUnweight W.U)
  have hK : Integrable K (μ.prod volume) :=
    (native_fourier_forcing_product_L1 hν w.path t.property.1 t.property.2 hm rep).1
  have hJ : IntervalIntegrable J volume 0 t.val :=
    (fourierman_elapsed_duhamel volume qfaWave qfaWave_measurable hν
      w.duration_pos.le W.U W.U t).1
  have inside : ∀ᵐ s ∂μ, s ∈ Ioo (0 : ℝ) t.val := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (0 : ℝ)) (b := t.val)),
      ae_restrict_of_ae (volume.ae_ne t.val)] with s hs hne
    exact ⟨hs.1,lt_of_le_of_ne hs.2 hne⟩
  have r := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc le_rfl t.property.2) rep
  have hmatch : ∀ᵐ s ∂μ, (fun ξ => K (s,ξ)) =ᵐ[volume] J s := by
    filter_upwards [inside,r] with s hs he
    have hs' : s ∈ Ioc (0 : ℝ) w.duration := ⟨hs.1,hs.2.le.trans t.property.2⟩
    filter_upwards [he,native_lagged_from_spatial W h hs' hs.2] with ξ hf' hj
    change wholeSpaceHeatFactor ν (t.val-s) ξ • f (s,ξ) = J s ξ
    rw [hf',hj]
  have eq := coe_integral_L1_family hJ.1 hK hmatch
  simpa only [J,K,μ,intervalIntegral.integral_of_le t.property.1.le] using eq

/-- The sole remaining spatial convolution premise now supplies
the exact Fourierman fixed point and all existing S03a consumers.
S01 continuity is supplied by its candidate proof, not an input. -/
theorem edge_S02_of_spatial (h : NativeSpatialConvolution3)
    {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) :
    ∃ W : NativeFourierWindow w, NativeLaggedReadout W ∧
      W.U = W.A - fouriermanPathDuhamel volume qfaWave qfaWave_measurable
        hν w.duration_pos.le W.U W.U := by
  obtain ⟨W⟩ := edge_S01 w
  have read := edge_S02_readout_of_spatial W (spatial_convolution_of_native W h)
  exact ⟨W,read,edge_S02_fixed_point W read⟩

end
end AttackOnStokes.QFAEquivalence3.BottomUp
