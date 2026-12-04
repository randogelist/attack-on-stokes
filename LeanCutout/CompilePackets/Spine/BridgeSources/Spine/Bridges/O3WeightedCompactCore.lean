import Spine.Bridges.O3EuclideanAnnularCurl
import Spine.Bridges.ProjectedDensity
import Spine.Bridges.CriticalPhysicalReality
import Spine.Bridges.WeakQFDimensionalGeneralisation
import Spine.Bridges.EuclideanBessel

/-!
# O3.4: compact solenoidal tests in every even Bessel order

The normed space is the very FourierTrace L² space, interpreted as
normalized order-2m coordinates. No new Fourier normalization is
introduced. The existing physical_dense theorem supplies annular
cores. The dimensional curl construction approximates their real
inverse transforms in Schwartz topology. Multiplication by the
polynomial Bessel weight is continuous on Schwartz space, so the
same approximation converges in the chosen normalized Hilbert norm.

The theorem is density at native admissible spectra. It does not
claim density in arbitrary non-solenoidal spectra.
Source candidate, native compilation pending.
-/
namespace AttackOnStokes.Bridges.O3WeightedCompactCore

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv ComplexConjugate
open D3_QFB.EnergyPath O3EuclideanCurlCore
open WeakQFDimensional

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev RTest (d : ℕ) := SchwartzMap (Vec d) (Vec d)
abbrev CTest (d : ℕ) := SchwartzMap (Vec d) (FourierTrace.Velocity d)
abbrev Spectrum (d : ℕ) := FourierTrace.Field (FourierTrace.euclidean d)

def weight (d m : ℕ) (ξ : Vec d) : ℝ :=
  (FourierTrace.euclidean d).m ξ ^ m

theorem weight_growth (d m : ℕ) : (weight d m).HasTemperateGrowth := by
  change (fun ξ : Vec d => (1+4*Real.pi^2*‖ξ‖^2)^m).HasTemperateGrowth
  fun_prop

/-- The order 2m normalized coefficient map on real Schwartz fields. -/
def normalized (d m : ℕ) : RTest d →L[ℝ] Spectrum d :=
  (SchwartzMap.toLpCLM ℝ (FourierTrace.Velocity d) 2 volume).comp
    ((SchwartzMap.smulLeftCLM (FourierTrace.Velocity d) (weight d m)).comp
      ((fourierCLM ℝ (CTest d)).comp (SchwartzMap.postcompCLM (complexify d))))

theorem normalized_ae (d m : ℕ) (f : RTest d) :
    (fun ξ => normalized d m f ξ) =ᵐ[volume]
      (fun ξ => weight d m ξ • (𝓕 (f.postcompCLM (complexify d)) : CTest d) ξ) := by
  let G := 𝓕 (f.postcompCLM (complexify d)) : CTest d
  let Q := SchwartzMap.smulLeftCLM (FourierTrace.Velocity d) (weight d m) G
  change (fun ξ => Q.toLp 2 volume ξ) =ᵐ[volume] _
  filter_upwards [Q.coeFn_toLp 2 volume] with ξ h
  rw [h,show Q ξ=weight d m ξ • G ξ from
    SchwartzMap.smulLeftCLM_apply_apply (weight_growth d m) G ξ]

/-- Compact solenoidal Schwartz fields form a real linear test core.
The divergence is expressed by the actual Schwartz derivatives. -/
def spatialCore (d : ℕ) : Submodule ℝ (RTest d) where
  carrier := {f | HasCompactSupport (f : Vec d → Vec d) ∧
    ∀ x : Vec d, (∑ i : Fin d, (LineDeriv.lineDerivOp (coordinateVector i) f x) i)=0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine ⟨hf.1.add hg.1,fun x => ?_⟩
    change (∑ i : Fin d,(lineDerivOpCLM ℝ (RTest d) (coordinateVector i) (f+g) x) i)=0
    simp only [map_add,SchwartzMap.add_apply,PiLp.add_apply,Finset.sum_add_distrib,
      hf.2 x,hg.2 x,add_zero]
  smul_mem' c f hf := by
    refine ⟨hf.1.smul_left,fun x => ?_⟩
    change (∑ i : Fin d,(lineDerivOpCLM ℝ (RTest d) (coordinateVector i) (c • f) x) i)=0
    simp only [map_smul,SchwartzMap.smul_apply,PiLp.smul_apply,smul_eq_mul,
      ← Finset.mul_sum,hf.2 x,mul_zero]

theorem native_test {d : ℕ} (f : spatialCore d) :
    test (D3_QFB.EnergyPath.euclidean d) (f.val : Vec d → Vec d) ∧
      ∀ x : Vec d,(∑ i : Fin d,dx (D3_QFB.EnergyPath.euclidean d) f.val i x i)=0 := by
  refine ⟨⟨f.property.1,fun x => (f.val.smooth ⊤).comp
    (contDiff_const.add contDiff_id)⟩,?_⟩
  intro x
  simp_rw [dx_eq_fderiv _ (f.val.smooth ⊤),
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact f.property.2 x

theorem mem_spatialCore {d : ℕ} (f : RTest d)
    (ht : test (D3_QFB.EnergyPath.euclidean d) (f : Vec d → Vec d))
    (sol : ∀ x : Vec d,(∑ i : Fin d,dx (D3_QFB.EnergyPath.euclidean d) f i x i)=0) :
    f∈spatialCore d := by
  refine ⟨ht.1,fun x => ?_⟩
  simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ← dx_eq_fderiv _ (f.smooth ⊤)]
  exact sol x

/-- All approximants are normalized Fourier coordinates of actual
compact solenoidal tests, not annular physical tests. -/
def spectralCore (d m : ℕ) : Submodule ℝ (Spectrum d) :=
  (spatialCore d).map (normalized d m).toLinearMap

private theorem forward_coord {d : ℕ} (G : CTest d) (i : Fin d) :
    (𝓕 (G.postcompCLM (EuclideanSpace.proj (𝕜:=ℂ) i)) : SchwartzMap (Vec d) ℂ) =
      (𝓕 G).postcompCLM (EuclideanSpace.proj (𝕜:=ℂ) i) := by
  let L : FourierTrace.Velocity d →L[ℂ] ℂ := EuclideanSpace.proj i
  apply SchwartzMap.ext
  intro x
  change (∫ ξ : Vec d, Real.fourierChar (-inner ℝ ξ x) • L (G ξ)) =
    L (∫ ξ : Vec d,Real.fourierChar (-inner ℝ ξ x) • G ξ)
  rw [← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff x).mpr G.integrable)]
  apply integral_congr_ae
  exact .of_forall fun ξ => by simp only [Circle.smul_def,map_smul]

private theorem inverse_coord {d : ℕ} (G : CTest d) (i : Fin d) :
    (𝓕⁻ (G.postcompCLM (EuclideanSpace.proj (𝕜:=ℂ) i)) : SchwartzMap (Vec d) ℂ) =
      (𝓕⁻ G).postcompCLM (EuclideanSpace.proj (𝕜:=ℂ) i) := by
  apply (fourierEquiv ℂ (SchwartzMap (Vec d) ℂ)).injective
  change 𝓕 (𝓕⁻ (G.postcompCLM (EuclideanSpace.proj (𝕜:=ℂ) i))) =
    𝓕 ((𝓕⁻ G).postcompCLM (EuclideanSpace.proj (𝕜:=ℂ) i))
  rw [fourier_fourierInv_eq,forward_coord,fourier_fourierInv_eq]

private theorem inverse_real {d : ℕ} (G : CTest d)
    (herm : ∀ᵐ ξ ∂volume,
      ∀ i : Fin d, G (-ξ) i=conj (G ξ i)) (x : Vec d) :
    FourierProjection.conjugate d ((𝓕⁻ G : CTest d) x) =
      (𝓕⁻ G : CTest d) x := by
  have H : ∀ᵐ ξ ∂volume, FourierProjection.conjugate d (G (-ξ))=G ξ := by
    filter_upwards [herm] with ξ h
    ext i
    simp only [FourierProjection.conjugate_apply,h,Complex.conj_conj]
  have C : ∀ (c : ℂ) (z : FourierTrace.Velocity d),
      FourierProjection.conjugate d (c • z)=conj c • FourierProjection.conjugate d z := by
    intro c z
    ext i
    simp only [FourierProjection.conjugate_apply,PiLp.smul_apply,smul_eq_mul,map_mul]
  have H' := CriticalPhysicalReality.synthesis_real (volume : Measure (Vec d))
    (id : Vec d → Vec d) (fun _ => rfl) (FourierProjection.conjugate d) C G H x
  simpa only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq,
    Mejor.Fourierman.fouriermanSynthesis,id_eq] using H'

/-- The real inverse transform of a Hermitian annular transverse
spectrum is a Schwartz limit of the actual compact test core. -/
theorem annular_limit {d : ℕ} (G : CTest d)
    (compact : HasCompactSupport (G : Vec d → FourierTrace.Velocity d))
    (near0 : ∀ᶠ ξ in 𝓝 (0:Vec d),G ξ=0)
    (transverse : ∀ ξ : Vec d,∑ i : Fin d,(ξ i:ℂ)*G ξ i=0)
    (herm : ∀ᵐ ξ ∂volume,∀ i : Fin d,G (-ξ) i=conj (G ξ i)) :
    ∃ (f : RTest d) (z : ℕ → RTest d),
      (∀ k,z k∈spatialCore d) ∧ Tendsto z atTop (𝓝 f) ∧
        (𝓕 (f.postcompCLM (complexify d)) : CTest d)=G := by
  let q (i : Fin d) := G.postcompCLM (EuclideanSpace.proj (𝕜:=ℂ) i)
  have hc (i : Fin d) : HasCompactSupport (q i : Vec d → ℂ) :=
    compact.mono' (fun x hx => subset_tsupport _ (fun h => hx (by
      change G x i=0; rw [h]; rfl)))
  have h0 (i : Fin d) : q i =ᶠ[𝓝 (0:Vec d)] fun _ => (0:ℂ) := by
    filter_upwards [near0] with ξ h
    change G ξ i=0
    rw [h]; rfl
  obtain ⟨f,z,hf,hz,lim⟩ := O3EuclideanAnnularCurl.annular_inverse_test_approximation
    q hc h0 transverse
  refine ⟨f,z,fun k => mem_spatialCore (z k) (hz k).1 (hz k).2,lim,?_⟩
  have e : f.postcompCLM (complexify d) = (𝓕⁻ G : CTest d) := by
    apply SchwartzMap.ext
    intro x
    ext i
    change (f x i : ℂ)=(𝓕⁻ G : CTest d) x i
    have H := congrArg (fun z : FourierTrace.Velocity d => z i) (inverse_real G herm x)
    change conj ((𝓕⁻ G : CTest d) x i)=(𝓕⁻ G : CTest d) x i at H
    have im : ((𝓕⁻ G : CTest d) x i).im=0 := by
      have hh := congrArg Complex.im H
      simp only [Complex.conj_im] at hh
      linarith
    rw [hf x i,show (𝓕⁻ (q i) : SchwartzMap (Vec d) ℂ) =
      (𝓕⁻ G).postcompCLM (EuclideanSpace.proj (𝕜:=ℂ) i) from inverse_coord G i]
    apply Complex.ext <;> simp [im]
  rw [e,fourier_fourierInv_eq]

private theorem recover {d m : ℕ} (u : FourierTrace.solenoidal (FourierTrace.euclidean d))
    (f : RTest d)
    (read : (fun ξ => (𝓕 (f.postcompCLM (complexify d)) : CTest d) ξ) =ᵐ[volume]
      FourierTrace.coefficients (FourierTrace.euclidean d) (2*(m:ℝ)) u) :
    normalized d m f=u.val := by
  apply Lp.ext
  filter_upwards [normalized_ae d m f,read] with ξ h hr
  rw [h,hr]
  unfold weight FourierTrace.coefficients
  rw [smul_smul]
  have hp := zero_lt_one.trans_le ((FourierTrace.euclidean d).one_le ξ)
  rw [show -(2*(m:ℝ))/2=-(m:ℝ) by ring,Real.rpow_neg hp.le,
    Real.rpow_natCast,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),one_smul]

/-- At every even nonnegative Bessel order, compact solenoidal tests
approximate every native admissible normalized spectrum in L².
In particular the high-order jet norm may be chosen arbitrarily
large. The core is a submodule of the original ambient spectrum. -/
theorem native_weighted_dense (d m : ℕ) (hd : 0<d)
    (u : FourierTrace.solenoidal (FourierTrace.euclidean d)) :
    u.val ∈ closure (spectralCore d m : Set (Spectrum d)) := by
  have core : ∀ v ∈ EuclideanDensity.physicalCore (d:=d) (2*(m:ℝ)),
      v.val∈closure (spectralCore d m : Set (Spectrum d)) := by
    intro v hv
    obtain ⟨g,he,hs,hc,eta,hEta,h0⟩ := hv
    let G : CTest d := hc.toSchwartzMap hs
    have g_eq : (fun ξ => G ξ) =ᵐ[volume]
        FourierTrace.coefficients (FourierTrace.euclidean d) (2*(m:ℝ)) v := he.symm
    have ht : ∀ ξ : Vec d,∑ i : Fin d,(ξ i:ℂ)*G ξ i=0 := by
      have ae0 : (fun ξ : Vec d => ∑ i : Fin d,(ξ i:ℂ)*G ξ i) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [g_eq,v.property] with ξ h hg
        rw [h]
        unfold FourierTrace.coefficients
        simp only [PiLp.smul_apply,Complex.real_smul]
        have hv : ∑ i : Fin d,(ξ i:ℂ)*v.val ξ i=0 := hg.2
        simp_rw [mul_left_comm (↑(ξ _):ℂ),← Finset.mul_sum,hv,mul_zero]
      have cont : Continuous (fun ξ : Vec d => ∑ i : Fin d,(ξ i:ℂ)*G ξ i) := by
        apply continuous_finsetSum
        intro i _
        exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul
          ((PiLp.continuous_apply 2 _ i).comp G.continuous)
      exact congrFun (Measure.eq_of_ae_eq (μ:=volume) ae0 cont continuous_const)
    have herm : ∀ᵐ ξ ∂volume,∀ i : Fin d,G (-ξ) i=conj (G ξ i) := by
      filter_upwards [g_eq,(FourierTrace.euclidean d).reflect_ae g_eq,
        FluxNorm.raw_reality (FourierTrace.euclidean d) (2*(m:ℝ)) v]
        with ξ h hn hr
      intro i
      rw [show G (-ξ)=FourierTrace.coefficients _ _ v (-ξ) from hn,h]
      exact congrArg (fun z : FourierTrace.Velocity d => z i) hr
    have near : ∀ᶠ ξ in 𝓝 (0:Vec d),G ξ=0 := by
      filter_upwards [Metric.ball_mem_nhds (0:Vec d) hEta] with ξ hx
      exact h0 ξ hx
    obtain ⟨f,z,hz,lim,hf⟩ := annular_limit G hc near ht herm
    have eq : normalized d m f=v.val := recover v f (by rw [hf]; exact g_eq)
    rw [← eq]
    apply mem_closure_of_tendsto ((normalized d m).continuous.continuousAt.tendsto.comp lim)
    exact .of_forall fun k => ⟨z k,hz k,rfl⟩
  have h := EuclideanDensity.physical_dense hd (2*(m:ℝ)) u
  obtain ⟨v,hv,lim⟩ := mem_closure_iff_seq_limit.mp h
  exact isClosed_closure.mem_of_tendsto
    (continuous_subtype_val.continuousAt.tendsto.comp lim)
    (.of_forall fun k => core (v k) (hv k))

/-- Direct approximation form: at any positive error tolerance
produce a literal compact smooth solenoidal field in the very
normalization used by the order-2m native Hilbert chart. -/
theorem native_weighted_approximation (d m : ℕ) (hd : 0<d)
    (u : FourierTrace.solenoidal (FourierTrace.euclidean d))
    {eps : ℝ} (he : 0<eps) :
    ∃ f : RTest d, test (D3_QFB.EnergyPath.euclidean d) (f : Vec d → Vec d) ∧
      (∀ x : Vec d, (∑ i : Fin d,dx (D3_QFB.EnergyPath.euclidean d) f i x i)=0) ∧
      ‖normalized d m f-u.val‖<eps := by
  obtain ⟨y,hy,hnear⟩ := Metric.mem_closure_iff.mp
    (native_weighted_dense d m hd u) eps he
  change y∈(spatialCore d).map (normalized d m).toLinearMap at hy
  obtain ⟨f,hf,hEq⟩ := hy
  have H := native_test (⟨f,hf⟩ : spatialCore d)
  refine ⟨f,H.1,H.2,?_⟩
  have e : normalized d m f=y := hEq
  rw [e]
  simpa only [dist_eq_norm,dist_comm,norm_sub_rev] using hnear

#check @native_weighted_approximation
#check @normalized_ae
#check @native_test
#check @native_weighted_dense
end
end AttackOnStokes.Bridges.O3WeightedCompactCore
