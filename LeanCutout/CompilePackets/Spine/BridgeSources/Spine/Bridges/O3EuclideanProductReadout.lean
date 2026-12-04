import Spine.Bridges.O3HomogeneousMixedProduct
import Spine.Bridges.DimensionalEnergyPath
import Spine.Bridges.CriticalConvolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# O3.4: Euclidean physical product readout

The product/convolution identity is extended from Schwartz functions
by continuity of actual L² pairings. At L¹ ∩ L² the classical Fourier
integral agrees a.e. with the Plancherel transform, by testing their
tempered distributions. A measurable representative may be used for
a Fourier coefficient without changing any homogeneous energy.

No weighted density assumption or fractional Sobolev embedding is
introduced. This is a source candidate, not native compiler evidence.
-/
namespace AttackOnStokes.Bridges.O3EuclideanProductReadout

open MeasureTheory Set Filter FourierTransform Real
open scoped ENNReal InnerProductSpace RealInnerProductSpace FourierTransform SchwartzMap
open D3_QFB.EnergyPath SobolevProduct

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Scalar (d : ℕ) := Lp ℂ 2 (volume : Measure (Vec d))

private def phase {d : ℕ} (z x : Vec d) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * ⟪x,z⟫_ℝ) : ℂ)*Complex.I)

private theorem phase_norm {d : ℕ} (z x : Vec d) :
    ‖phase z x‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

private def phaseLp {d : ℕ} (z : Vec d) :
    Lp ℂ ∞ (volume : Measure (Vec d)) :=
  (memLp_top_of_bound
    (show AEStronglyMeasurable (phase z) volume from
      (show Continuous (phase z) by unfold phase; fun_prop).aestronglyMeasurable)
    1 (.of_forall fun x => (phase_norm z x).le)).toLp _

private theorem phase_ae {d : ℕ} (z : Vec d) :
    (fun x => phaseLp z x) =ᵐ[volume] phase z :=
  MemLp.coeFn_toLp _

private def modulate {d : ℕ} (z : Vec d) :
    Scalar d →L[ℂ] Scalar d :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (phaseLp z)

private theorem modulate_ae {d : ℕ} (z : Vec d) (f : Scalar d) :
    (fun x => modulate z f x) =ᵐ[volume] fun x => phase z x*f x := by
  unfold modulate
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
    (r:=2) (phaseLp z) f,phase_ae z] with x hx hz
  simpa only [ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.mul_apply',hz] using hx

private def reflected {d : ℕ} (z : Vec d) :
    MeasurePreserving (fun x : Vec d => z-x) volume volume := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure (Vec d)) z).comp
      (Measure.measurePreserving_neg volume)

private def reflect {d : ℕ} (z : Vec d) : Scalar d →ₗᵢ[ℂ] Scalar d :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => z-x) (reflected z)

private def pair (d : ℕ) : Scalar d →L[ℂ] Scalar d →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2

private def physical {d : ℕ} (z : Vec d) (f g : Scalar d) : ℂ :=
  pair d (modulate z f) g

private def spectral {d : ℕ} (z : Vec d) (f g : Scalar d) : ℂ :=
  pair d (𝓕 f) (reflect z (𝓕 g))

private theorem physical_eq {d : ℕ} (z : Vec d) (f g : Scalar d) :
    physical z f g = 𝓕 (fun x => f x*g x) z := by
  unfold physical pair
  rw [ContinuousLinearMap.lpPairing_eq_integral,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [modulate_ae z f] with x hx
  rw [ContinuousLinearMap.mul_apply',hx]
  simp only [phase,smul_eq_mul]
  ring

private theorem spectral_eq {d : ℕ} (z : Vec d) (f g : Scalar d) :
    spectral z f g =
      CriticalConvolution.coefficient volume (𝓕 f : Scalar d) (𝓕 g : Scalar d) z := by
  unfold spectral pair CriticalConvolution.coefficient
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (𝓕 g : Scalar d) (reflected z)]
    with x hx
  change (𝓕 f : Scalar d) x * reflect z (𝓕 g) x = _
  rw [show reflect z (𝓕 g) x = (𝓕 g : Scalar d) (z-x) from hx]

private theorem physical_cont {d : ℕ} (z : Vec d) :
    Continuous (fun p : Scalar d × Scalar d => physical z p.1 p.2) :=
  ((pair d).continuous.comp ((modulate z).continuous.comp continuous_fst)).clm_apply
    continuous_snd

private theorem spectral_cont {d : ℕ} (z : Vec d) :
    Continuous (fun p : Scalar d × Scalar d => spectral z p.1 p.2) := by
  let L := Lp.fourierTransformₗᵢ (Vec d) ℂ
  exact ((pair d).continuous.comp (L.continuous.comp continuous_fst)).clm_apply
    ((reflect z).continuous.comp (L.continuous.comp continuous_snd))

private theorem on_core {d : ℕ} (z : Vec d) (f g : 𝓢(Vec d,ℂ)) :
    physical z (f.toLp 2) (g.toLp 2) = spectral z (f.toLp 2) (g.toLp 2) := by
  rw [physical_eq,spectral_eq,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  have hp : (fun x => f.toLp 2 x*g.toLp 2 x) =ᵐ[volume] fun x => f x*g x :=
    (f.coeFn_toLp 2).mul (g.coeFn_toLp 2)
  rw [Real.fourier_congr_ae hp]
  have hc : 𝓕 (fun x => f x*g x) z =
      CriticalConvolution.coefficient volume (fun x => 𝓕 f x) (fun x => 𝓕 g x) z := by
    simpa only [SchwartzMap.fourier_coe,SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply'] using CriticalConvolution.schwartz_product f g z
  rw [hc]
  unfold CriticalConvolution.coefficient
  apply integral_congr_ae
  filter_upwards [(𝓕 f).coeFn_toLp 2,
    (reflected z).quasiMeasurePreserving.ae ((𝓕 g).coeFn_toLp 2)] with x hx hy
  rw [hx,hy]

/-- Equality of the classical Fourier integral of the L¹ product and
the convolution of the two L² transforms, at every frequency. -/
theorem product_convolution {d : ℕ} (f g : Scalar d) (z : Vec d) :
    𝓕 (fun x => f x*g x) z =
      CriticalConvolution.coefficient volume (𝓕 f : Scalar d) (𝓕 g : Scalar d) z := by
  rw [← physical_eq,← spectral_eq]
  have dense := SchwartzMap.denseRange_toLpCLM
    (E:=Vec d) (F:=ℂ) (μ:=volume) (p:=2) ENNReal.ofNat_ne_top
  have core (a : 𝓢(Vec d,ℂ)) (b : Scalar d) :
      physical z (a.toLp 2) b = spectral z (a.toLp 2) b := by
    apply DenseRange.induction_on
      (p:=fun b : Scalar d => physical z (a.toLp 2) b = spectral z (a.toLp 2) b)
      dense b
    · exact isClosed_eq ((physical_cont z).comp (continuous_const.prodMk continuous_id))
        ((spectral_cont z).comp (continuous_const.prodMk continuous_id))
    · intro c
      exact on_core z a c
  apply DenseRange.induction_on
    (p:=fun f : Scalar d => physical z f g = spectral z f g) dense f
  · exact isClosed_eq ((physical_cont z).comp (continuous_id.prodMk continuous_const))
      ((spectral_cont z).comp (continuous_id.prodMk continuous_const))
  · intro a
    exact core a g

/-- On L¹ ∩ L² the Fourier integral is the actual L² transform.
The distributional comparison uses real compact tests complexified
without changing their support. -/
theorem fourier_L1_L2 {d : ℕ} (f : Vec d → ℂ)
    (hi : Integrable f) (hf : MemLp f 2 volume) :
    (fun x => (𝓕 (hf.toLp f) : Scalar d) x) =ᵐ[volume] 𝓕 f := by
  let u := hf.toLp f
  let F : Vec d → ℂ := 𝓕 f
  have hc : Continuous F := by
    have h := (Lp.fourierTransform ((memLp_one_iff_integrable.mpr hi).toLp f)).continuous
    simpa only [F,Real.fourierTransform_toLp] using h
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 u : Scalar d)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let phi := hs'.toSchwartzMap hg'
  have H := congrArg (fun t : 𝓢'(Vec d,ℂ) => t phi)
    (Lp.fourier_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at H
  calc
    _ = ∫ x, phi x • (𝓕 u : Scalar d) x := by rfl
    _ = ∫ x, (𝓕 phi) x • u x := H.symm
    _ = ∫ x, (𝓕 phi) x • f x := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hf] with x hx
      rw [show u x=f x from hx]
    _ = ∫ x, phi x • F x := by
      have hh := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (L:=innerₗ (Vec d))
        Real.continuous_fourierChar continuous_inner phi.integrable hi
      simpa only [F,SchwartzMap.fourier_coe,smul_eq_mul,
        ContinuousLinearMap.mul_apply',Real.fourier_eq,LinearMap.flip_apply,
        real_inner_comm] using hh
    _ = _ := by rfl

/-- The weighted frequency energies are unchanged by changing a.e.
representatives. -/
theorem energy_congr {d : ℕ} (m : ℕ) {f g : Vec d → ℂ}
    (h : f =ᵐ[volume] g) :
    energy volume CriticalKernel.length m (fun x => ‖f x‖ₑ) =
      energy volume CriticalKernel.length m (fun x => ‖g x‖ₑ) := by
  unfold energy
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

private theorem scalar_norm_sq {d : ℕ} (u : Scalar d) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  have hn : 0 ≤ ∫ x, ‖u x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  rw [Lp.norm_def,(Lp.memLp u).eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠∞)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _),
    show (2:ℝ)⁻¹=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sq_sqrt hn]

/-- Full physical L² product bound for an essentially bounded L²
reference. The squared Fourier energy uses the actual Plancherel
representatives; all measurable replacements are a.e. equal. -/
theorem euclidean_scalar_product (n : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ f g : Scalar (n+2), MemLp (fun x => g x) ∞ volume →
        MemLp (fun x => f x*g x) 2 volume ∧
        ENNReal.ofReal (∫ x, ‖f x*g x‖^2) ≤
          K*energy volume CriticalKernel.length 1
            (fun k => ‖(𝓕 f : Scalar (n+2)) k‖ₑ)*
            energy volume CriticalKernel.length (n+1)
              (fun k => ‖(𝓕 g : Scalar (n+2)) k‖ₑ) := by
  obtain ⟨K,hK,bound⟩ := O3HomogeneousMixedProduct.euclidean n
  refine ⟨K,hK,?_⟩
  intro f g hgb
  have hp : MemLp (fun x => f x*g x) 2 volume := hgb.mul' (Lp.memLp f)
  have hi := (Lp.memLp f).integrable_mul (Lp.memLp g)
  let h := hp.toLp (fun x => f x*g x)
  let A := (Lp.aestronglyMeasurable (𝓕 f : Scalar (n+2))).mk (𝓕 f)
  let B := (Lp.aestronglyMeasurable (𝓕 g : Scalar (n+2))).mk (𝓕 g)
  have ma : Measurable A :=
    (Lp.aestronglyMeasurable (𝓕 f : Scalar (n+2))).stronglyMeasurable_mk.measurable
  have mb : Measurable B :=
    (Lp.aestronglyMeasurable (𝓕 g : Scalar (n+2))).stronglyMeasurable_mk.measurable
  have ha : (fun x => (𝓕 f : Scalar (n+2)) x) =ᵐ[volume] A :=
    (Lp.aestronglyMeasurable (𝓕 f : Scalar (n+2))).ae_eq_mk
  have hb : (fun x => (𝓕 g : Scalar (n+2)) x) =ᵐ[volume] B :=
    (Lp.aestronglyMeasurable (𝓕 g : Scalar (n+2))).ae_eq_mk
  have conv (z : Vec (n+2)) :
      𝓕 (fun x => f x*g x) z = CriticalConvolution.coefficient volume A B z := by
    rw [product_convolution]
    unfold CriticalConvolution.coefficient
    apply integral_congr_ae
    filter_upwards [ha,(reflected z).quasiMeasurePreserving.ae hb] with x hx hy
    rw [hx,hy]
  have hpoint (z : Vec (n+2)) :
      ‖𝓕 (fun x => f x*g x) z‖ₑ ≤
        envelope volume (fun x => ‖A x‖ₑ) (fun x => ‖B x‖ₑ) z := by
    rw [conv]
    simpa only [CriticalConvolution.coefficient,envelope,enorm_mul] using
      enorm_integral_le_lintegral_enorm (μ:=volume) (fun x => A x*B (z-x))
  have read : (∫ x, ‖f x*g x‖^2) = ‖h‖^2 := by
    rw [scalar_norm_sq]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hp] with x hx
    rw [show h x=f x*g x from hx]
  have sq : ENNReal.ofReal (‖(𝓕 h : Scalar (n+2))‖^2) =
      energy volume CriticalKernel.length 0 (fun x => ‖(𝓕 h : Scalar (n+2)) x‖ₑ) := by
    rw [scalar_norm_sq]
    rw [ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp (𝓕 h : Scalar (n+2))).integrable_norm_pow (p:=2) (by decide))
      (.of_forall fun _ => sq_nonneg _)]
    unfold energy factor
    simp only [pow_zero,Real.sqrt_one,ENNReal.ofReal_one,one_mul,
      ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  refine ⟨hp,?_⟩
  rw [read,← Lp.norm_fourier_eq h,sq,
    energy_congr 0 (fourier_L1_L2 _ hi hp),
    energy_congr 1 ha,energy_congr (n+1) hb]
  apply le_trans _ (bound _ _ ma.enorm mb.enorm)
  unfold energy
  apply lintegral_mono
  intro z
  exact pow_le_pow_left' (mul_le_mul_right (hpoint z) _) 2

#check @product_convolution
#check @fourier_L1_L2
#check @euclidean_scalar_product
end
end AttackOnStokes.Bridges.O3EuclideanProductReadout
