import Spine.Bridges.QFAAdmissionO1
import QFALC005.Density
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # O1/M1: dimensional weak gradient / Plancherel calibration

Port of the physical compact-test, multiplier representative and L2
energy arguments in the retained MethbokeAddon.QuasiFeffermanA.H1Fourier,
FourierMultipliers, H1Spectral and QFA.Endpoints.Representation.Complexification
sources (Methboke fb78468d9a9e3b6586b06b3461d485a4127a37e3).
Reuse the arbitrary-dimensional compact Schwartz density backport
QFALC005.Density. The physical Lp field, complexification and Fourier
transform are precisely those in WeakQFDimensional; no alternative
spectral datum is selected.

Prepared unconditional proof candidates for the spatial calibration and
dimension-four admission. Native elaboration and exact certification
remain pending. No claim for general d>=5 admission is made here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionGradient

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology ContDiff InnerProductSpace BigOperators FourierTransform SchwartzMap LineDeriv
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM QFAAdmissionO1

noncomputable section

abbrev CVec (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev CL2 (d : ℕ) := Lp (CVec d) 2 (volume : Measure (Vec d))

variable {d : ℕ}

/-- The compact scalar test version of the supplied vector weak derivative. -/
def RealTestWeak {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (u g : Lp F 2 (volume : Measure (Vec d))) (e : Vec d) : Prop :=
  ∀ (ψ : Vec d → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x : Vec d, (fderiv ℝ ψ x e) • u x) = -(∫ x : Vec d, ψ x • g x)

private theorem test_smul_integrable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Lp F 2 (volume : Measure (Vec d))) {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => ψ x • v x) volume :=
  ((Lp.memLp v).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hψ hc

/-- Componentwise complexification is an isometry at the exact native CLM. -/
theorem complexify_norm (v : Vec d) : ‖complexify d v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  change ‖(v j : ℂ)‖^2 = ‖v j‖^2
  rw [Complex.norm_real]

theorem complexifyLp_norm (v : Field (euclidean d)) :
    ‖(complexify d).compLp v‖ = ‖v‖ := by
  apply le_antisymm
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(complexify d).coeFn_compLp v] with x hx
    rw [hx, complexify_norm]
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(complexify d).coeFn_compLp v] with x hx
    rw [hx, complexify_norm]

theorem wholeFourier_norm (v : Field (euclidean d)) : ‖wholeFourier d v‖ = ‖v‖ := by
  calc
    ‖wholeFourier d v‖ = ‖(complexify d).compLp v‖ :=
      (Lp.fourierTransformₗᵢ (Vec d) (CVec d)).norm_map _
    _ = ‖v‖ := complexifyLp_norm v

private theorem integral_complexify (v : Field (euclidean d)) (ψ : Vec d → ℝ)
    (hi : Integrable (fun x => ψ x • v x) volume) :
    (∫ x : Vec d, ψ x • (complexify d).compLp v x) =
      complexify d (∫ x : Vec d, ψ x • v x) := by
  calc
    (∫ x : Vec d, ψ x • (complexify d).compLp v x) =
        ∫ x : Vec d, complexify d (ψ x • v x) := by
      apply integral_congr_ae
      filter_upwards [(complexify d).coeFn_compLp v] with x hx
      rw [hx, map_smul]
    _ = _ := (complexify d).integral_comp_comm hi

private theorem complexify_weak {u g : Field (euclidean d)} {e : Vec d}
    (h : RealTestWeak u g e) :
    RealTestWeak ((complexify d).compLp u) ((complexify d).compLp g) e := by
  intro ψ hψ hc
  have hU := test_smul_integrable u
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const : Continuous (fun x => fderiv ℝ ψ x e))
    (hc.fderiv_apply ℝ e)
  have hG := test_smul_integrable g hψ.continuous hc
  calc
    (∫ x : Vec d, (fderiv ℝ ψ x e) • (complexify d).compLp u x) =
        complexify d (∫ x : Vec d, (fderiv ℝ ψ x e) • u x) :=
      integral_complexify u _ hU
    _ = complexify d (-(∫ x : Vec d, ψ x • g x)) :=
      congrArg (complexify d) (h ψ hψ hc)
    _ = -(complexify d (∫ x : Vec d, ψ x • g x)) :=
      (complexify d).map_neg _
    _ = -(∫ x : Vec d, ψ x • (complexify d).compLp g x) :=
      congrArg Neg.neg (integral_complexify g _ hG).symm

/-- The actual directional derivative of a scalar test multiplied by a
fixed coordinate vector. -/
private theorem dx_test_smul (ψ : Vec d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (z x : Vec d) :
    dx (euclidean d) (fun y => ψ y • z) i x =
      (fderiv ℝ ψ x (EuclideanSpace.single i 1)) • z := by
  let e : Vec d := EuclideanSpace.single i 1
  have hh : HasDerivAt (fun s : ℝ => ψ (x + s • e) • z)
      ((fderiv ℝ ψ x e) • z) 0 := by
    change HasLineDerivAt ℝ (fun y : Vec d => ψ y • z)
      ((fderiv ℝ ψ x e) • z) x e
    simpa only [ContinuousLinearMap.smulRight_apply] using
      ((hψ.differentiable (by simp) x).hasFDerivAt.smul_const z).hasLineDerivAt e
  change deriv (fun s : ℝ => ψ (x + s • e) • z) 0 = _
  exact hh.deriv

/-- Convert the literal physical vector tests to compact scalar tests on
the actual L2 fields. Both tested scalar-vector products are integrable. -/
theorem realTest_of_weakGradient
    (u : Field (euclidean d)) (v : Vec d → Vec d)
    (g : Fin d → Vec d → Vec d) (G : Fin d → Field (euclidean d))
    (hu : (fun x => u x) =ᵐ[volume] v)
    (hG : ∀ i, (fun x => G i x) =ᵐ[volume] g i)
    (hweak : weakGradient (euclidean d) v g) (i : Fin d) :
    RealTestWeak u (G i) (EuclideanSpace.single i 1) := by
  intro ψ hψ hc
  let e : Vec d := EuclideanSpace.single i 1
  have hv := test_smul_integrable u
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const : Continuous (fun x => fderiv ℝ ψ x e))
    (hc.fderiv_apply ℝ e)
  have hg := test_smul_integrable (G i) hψ.continuous hc
  apply PiLp.ext
  intro j
  let z : Vec d := EuclideanSpace.basisFun (Fin d) ℝ j
  let P : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
  let φ : Vec d → Vec d := fun x => ψ x • z
  have ht : test (euclidean d) φ := by
    refine ⟨hc.smul_right, ?_⟩
    intro x
    change ContDiff ℝ ∞ (fun y : Vec d => ψ (x+y) • z)
    exact (hψ.comp (contDiff_const.add contDiff_id)).smul contDiff_const
  have hRaw := hweak i φ ht
  have h : (∫ x : Vec d, ⟪g i x, φ x⟫_ℝ) =
      -(∫ x : Vec d, ⟪v x, dx (euclidean d) φ i x⟫_ℝ) := by
    change (∫ x : Vec d, ⟪g i x, φ x⟫_ℝ ∂(euclidean d).μ) =
      -(∫ x : Vec d, ⟪v x, dx (euclidean d) φ i x⟫_ℝ ∂(euclidean d).μ)
    exact hRaw
  have hgPair : (∫ x : Vec d, P (ψ x • G i x)) =
      ∫ x : Vec d, ⟪g i x, φ x⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hG i] with x hx
    simp only [φ, real_inner_smul_right, z, EuclideanSpace.inner_basisFun_real, map_smul, smul_eq_mul]
    change ψ x * G i x j = ψ x * g i x j
    rw [hx]
  have huPair : (∫ x : Vec d, P ((fderiv ℝ ψ x e) • u x)) =
      ∫ x : Vec d, ⟪v x, dx (euclidean d) φ i x⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [show dx (euclidean d) φ i x = (fderiv ℝ ψ x e) • z from dx_test_smul ψ hψ i z x]
    simp only [real_inner_smul_right, z, EuclideanSpace.inner_basisFun_real, map_smul, smul_eq_mul]
    change fderiv ℝ ψ x e * u x j = fderiv ℝ ψ x e * v x j
    rw [hx]
  change P (∫ x : Vec d, (fderiv ℝ ψ x e) • u x) =
    P (-(∫ x : Vec d, ψ x • G i x))
  rw [map_neg]
  calc
    P (∫ x : Vec d, (fderiv ℝ ψ x e) • u x) =
        ∫ x : Vec d, P ((fderiv ℝ ψ x e) • u x) :=
      (P.integral_comp_comm hv).symm
    _ = ∫ x : Vec d, ⟪v x, dx (euclidean d) φ i x⟫_ℝ := huPair
    _ = -(∫ x : Vec d, ⟪g i x, φ x⟫_ℝ) := by
      simpa only [neg_neg] using (congrArg Neg.neg h).symm
    _ = -(∫ x : Vec d, P (ψ x • G i x)) :=
      congrArg Neg.neg hgPair.symm
    _ = -P (∫ x : Vec d, ψ x • G i x) :=
      congrArg Neg.neg (P.integral_comp_comm hg)

private theorem real_smul_complexVector (r : ℝ) (z : (CVec d)) :
    r • z = (r : ℂ) • z := by
  apply PiLp.ext
  intro j
  change r • z j = (r : ℂ) * z j
  exact Complex.real_smul

/-- A scalar multiplier equality of actual L2 distributions determines the
chosen locally integrable representatives almost everywhere. -/
theorem ae_eq_of_const_smul_real_multiplier_distribution
    (q h : (CL2 d)) (c : ℂ) (m : (Vec d) → ℝ)
    (hm_cont : Continuous m) (hm_temp : m.HasTemperateGrowth)
    (hEq : (q : 𝓢'((Vec d), (CVec d))) =
      c • TemperedDistribution.smulLeftCLM (CVec d)
        (fun x : (Vec d) => (m x : ℂ))
        (h : 𝓢'((Vec d), (CVec d)))) :
    (fun x : (Vec d) => q x) =ᵐ[volume]
      (fun x : (Vec d) => (c * (m x : ℂ)) • h x) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp q).locallyIntegrable (by norm_num)
  · exact MeasureTheory.LocallyIntegrable.continuous_smul (by fun_prop)
      ((Lp.memLp h).locallyIntegrable (by norm_num))
  · intro g hg g_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let test : 𝓢((Vec d), ℂ) := hg₁.toSchwartzMap hg₂
    have htest (x : (Vec d)) : test x = (g x : ℂ) := rfl
    have hm_complex : (fun x : (Vec d) => (m x : ℂ)).HasTemperateGrowth := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        ((Complex.ofRealCLM).hasTemperateGrowth.comp hm_temp)
    have hEval := congrArg (fun T : 𝓢'((Vec d), (CVec d)) => T test) hEq
    have hPair :
        (∫ x : (Vec d), (g x : ℂ) • q x) =
          c • ∫ x : (Vec d), ((m x : ℂ) * (g x : ℂ)) • h x := by
      simpa only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
        Lp.toTemperedDistribution_apply,
        SchwartzMap.smulLeftCLM_apply_apply hm_complex, htest, smul_eq_mul]
        using hEval
    calc
      (∫ x : (Vec d), g x • q x) =
          ∫ x : (Vec d), (g x : ℂ) • q x := by
        apply integral_congr_ae
        filter_upwards with x
        exact real_smul_complexVector (g x) (q x)
      _ = c • ∫ x : (Vec d), ((m x : ℂ) * (g x : ℂ)) • h x := hPair
      _ = ∫ x : (Vec d), c • (((m x : ℂ) * (g x : ℂ)) • h x) := by
        rw [integral_smul]
      _ = ∫ x : (Vec d), g x • ((c * (m x : ℂ)) • h x) := by
        apply integral_congr_ae
        filter_upwards with x
        calc
          c • (((m x : ℂ) * (g x : ℂ)) • h x) =
              (c * ((m x : ℂ) * (g x : ℂ))) • h x :=
            (mul_smul c ((m x : ℂ) * (g x : ℂ)) (h x)).symm
          _ = ((g x : ℂ) * (c * (m x : ℂ))) • h x := by
            congr 1
            ring
          _ = (g x : ℂ) • ((c * (m x : ℂ)) • h x) :=
            mul_smul (g x : ℂ) (c * (m x : ℂ)) (h x)
          _ = g x • ((c * (m x : ℂ)) • h x) :=
            (real_smul_complexVector (g x)
              ((c * (m x : ℂ)) • h x)).symm

/-- The real chain rule commutes a Schwartz directional derivative with the
actual scalar real-to-complex embedding. -/
theorem lineDeriv_postcomp_ofReal (ψ : 𝓢((Vec d), ℝ)) (e : (Vec d)) :
    ∂_{e} (ψ.postcompCLM Complex.ofRealCLM) =
      (∂_{e} ψ).postcompCLM Complex.ofRealCLM := by
  apply SchwartzMap.ext
  intro x
  change fderiv ℝ (fun y : (Vec d) => Complex.ofRealCLM (ψ y)) x e =
    Complex.ofRealCLM (fderiv ℝ ψ x e)
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x (ψ.hasFDerivAt x)).fderiv
  exact congrArg (fun L : (Vec d) →L[ℝ] ℂ => L e) h

private theorem weak_eq_on_complexified_real_schwartz
    {u du : (CL2 d)} {e : (Vec d)}
    (hweak : RealTestWeak u du e)
    (ψ : 𝓢((Vec d), ℝ)) (hcompact : HasCompactSupport (ψ : (Vec d) → ℝ)) :
    (du : 𝓢'((Vec d), (CVec d))) (ψ.postcompCLM Complex.ofRealCLM) =
      (∂_{e} (u : 𝓢'((Vec d), (CVec d))))
        (ψ.postcompCLM Complex.ofRealCLM) := by
  have htest := hweak ψ (ψ.smooth ⊤) hcompact
  have htest' : (∫ x : (Vec d), ψ x • du x) =
      -(∫ x : (Vec d), fderiv ℝ ψ x e • u x) := by
    simpa only [neg_neg] using congrArg Neg.neg htest.symm
  calc
    (du : 𝓢'((Vec d), (CVec d))) (ψ.postcompCLM Complex.ofRealCLM) =
        ∫ x : (Vec d), ψ x • du x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards with x
      exact (real_smul_complexVector (ψ x) (du x)).symm
    _ = -(∫ x : (Vec d), fderiv ℝ ψ x e • u x) := htest'
    _ = (∂_{e} (u : 𝓢'((Vec d), (CVec d))))
        (ψ.postcompCLM Complex.ofRealCLM) := by
      rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
        Lp.toTemperedDistribution_apply]
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards with x
      rw [lineDeriv_postcomp_ofReal]
      change fderiv ℝ ψ x e • u x = ((fderiv ℝ ψ x e : ℝ) : ℂ) • u x
      exact real_smul_complexVector (fderiv ℝ ψ x e) (u x)
  all_goals rfl

/-- Every real compact-test weak directional derivative is the actual complex
tempered-distribution derivative. All compact Schwartz tests are used; the
density premise is discharged by the retained proved density theorem. -/
theorem temperedDerivative_of_realTestWeakDirectionalDerivative
    {u du : (CL2 d)} {e : (Vec d)}
    (hweak : RealTestWeak u du e) :
    (du : 𝓢'((Vec d), (CVec d))) = ∂_{e} (u : 𝓢'((Vec d), (CVec d))) := by
  apply ContinuousLinearMap.ext_on
    ((SchwartzMap.qfa_dense_hasCompactSupport (E := Vec d) (F := ℂ)).mono
      Submodule.subset_span)
  intro φ hφ
  change
    (du : 𝓢'((Vec d), (CVec d))) φ =
      (∂_{e} (u : 𝓢'((Vec d), (CVec d)))) φ
  change HasCompactSupport (φ : (Vec d) → ℂ) at hφ
  let φr : 𝓢((Vec d), ℝ) := φ.postcompCLM Complex.reCLM
  let φi : 𝓢((Vec d), ℝ) := φ.postcompCLM Complex.imCLM
  have hrcompact : HasCompactSupport (φr : (Vec d) → ℝ) :=
    hφ.comp_left (g := Complex.reCLM) (by rfl)
  have hicompact : HasCompactSupport (φi : (Vec d) → ℝ) :=
    hφ.comp_left (g := Complex.imCLM) (by rfl)
  have hr := weak_eq_on_complexified_real_schwartz hweak φr hrcompact
  have hi := weak_eq_on_complexified_real_schwartz hweak φi hicompact
  have hsplit : φ = φr.postcompCLM Complex.ofRealCLM +
      Complex.I • φi.postcompCLM Complex.ofRealCLM := by
    apply SchwartzMap.ext
    intro x
    change φ x = ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (φ x)).symm
  rw [hsplit]
  simp only [map_add, map_smul, hr, hi]

/-- Fourier differentiation for one actual supplied L2 distributional first
derivative. No higher derivative is required. -/
theorem fourier_directionalDerivative_distribution
    {u du : (CL2 d)} {e : (Vec d)}
    (hweak : (du : 𝓢'((Vec d), (CVec d))) =
      ∂_{e} (u : 𝓢'((Vec d), (CVec d)))) :
    ((𝓕 du : (CL2 d)) : 𝓢'((Vec d), (CVec d))) =
      (2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM (CVec d)
          (fun ξ : (Vec d) => (inner ℝ ξ e : ℂ))
          ((𝓕 u : (CL2 d)) : 𝓢'((Vec d), (CVec d))) := by
  calc
    ((𝓕 du : (CL2 d)) : 𝓢'((Vec d), (CVec d))) =
        𝓕 (du : 𝓢'((Vec d), (CVec d))) :=
      (Lp.fourier_toTemperedDistribution_eq du).symm
    _ = 𝓕 (∂_{e} (u : 𝓢'((Vec d), (CVec d)))) := by rw [hweak]
    _ = (2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM (CVec d)
          (fun ξ : (Vec d) => (inner ℝ ξ e : ℂ))
          (𝓕 (u : 𝓢'((Vec d), (CVec d)))) := by
      simpa using TemperedDistribution.fourier_lineDerivOp_eq
        (u : 𝓢'((Vec d), (CVec d))) e
    _ = _ := by rw [Lp.fourier_toTemperedDistribution_eq u]

/-- The a.e. first-derivative Fourier identity from the actual L2 distribution
equation. The accepted generic multiplier theorem discharges identification
of representatives for the unbounded linear frequency coordinate. -/
theorem fourier_directionalDerivative_ae
    {u du : (CL2 d)} {e : (Vec d)}
    (hweak : (du : 𝓢'((Vec d), (CVec d))) =
      ∂_{e} (u : 𝓢'((Vec d), (CVec d)))) :
    (fun ξ : (Vec d) => (𝓕 du : (CL2 d)) ξ) =ᵐ[volume]
      (fun ξ : (Vec d) => ((2 * Real.pi * Complex.I) *
        (inner ℝ ξ e : ℂ)) • (𝓕 u : (CL2 d)) ξ) := by
  exact ae_eq_of_const_smul_real_multiplier_distribution
    (𝓕 du : (CL2 d)) (𝓕 u : (CL2 d)) (2 * Real.pi * Complex.I)
    (fun ξ : (Vec d) => inner ℝ ξ e) (by fun_prop) (by fun_prop)
    (fourier_directionalDerivative_distribution hweak)

/-- Literal compact real tests suffice for the a.e. Fourier derivative
identity of supplied complex vector L2 fields. -/
theorem fourier_of_realTestWeakDirectionalDerivative
    {u du : (CL2 d)} {e : (Vec d)}
    (hweak : RealTestWeak u du e) :
    (fun ξ : (Vec d) => (𝓕 du : (CL2 d)) ξ) =ᵐ[volume]
      (fun ξ : (Vec d) => ((2 * Real.pi * Complex.I) *
        (inner ℝ ξ e : ℂ)) • (𝓕 u : (CL2 d)) ξ) :=
  fourier_directionalDerivative_ae
    (temperedDerivative_of_realTestWeakDirectionalDerivative hweak)

/-- Plancherel on the very same gradient components, in every dimension. -/
theorem weakGradient_fourier_ae
    (u : Field (euclidean d)) (v : Vec d → Vec d)
    (g : Fin d → Vec d → Vec d) (G : Fin d → Field (euclidean d))
    (hu : (fun x => u x) =ᵐ[volume] v)
    (hG : ∀ i, (fun x => G i x) =ᵐ[volume] g i)
    (hweak : weakGradient (euclidean d) v g) :
    ∀ᵐ ξ : Vec d ∂volume, ∀ i : Fin d,
      wholeFourier d (G i) ξ =
        ((2 * Real.pi * Complex.I) * (inner ℝ ξ (EuclideanSpace.single i 1) : ℂ)) •
          wholeFourier d u ξ := by
  apply ae_all_iff.mpr
  intro i
  exact fourier_of_realTestWeakDirectionalDerivative
    (complexify_weak (realTest_of_weakGradient u v g G hu hG hweak i))

private theorem multiplier_norm_sq (b : ℝ) (z : CVec d) :
    ‖((2 * Real.pi * Complex.I) * (b : ℂ)) • z‖ ^ 2 =
      (2 * Real.pi) ^ 2 * b ^ 2 * ‖z‖ ^ 2 := by
  have h (a : ℝ) :
      ‖(((a : ℂ) * Complex.I) * (b : ℂ)) • z‖ ^ 2 =
        a ^ 2 * b ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_smul, mul_pow, Complex.sq_norm]
    simp only [Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_I, one_mul, pow_two, mul_assoc]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using h (2 * Real.pi)

private theorem sq_integrable {F : Type*} [NormedAddCommGroup F]
    (u : Lp F 2 (volume : Measure (Vec d))) :
    Integrable (fun x : Vec d => ‖u x‖^2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

private theorem real_energy (u : Field (euclidean d)) :
    (∫ x : Vec d, ‖u x‖^2) = ‖u‖^2 := by
  change (∫ x : Vec d, ‖u x‖^2 ∂(euclidean d).μ) = ‖u‖^2
  have h := L2.inner_def (𝕜:=ℝ) u u
  simpa only [real_inner_self_eq_norm_sq] using h.symm

private theorem complex_energy (u : CL2 d) :
    (∫ x : Vec d, ‖u x‖^2) = ‖u‖^2 := by
  have h := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) u u)
  rw [← integral_re] at h
  · simpa only [← norm_sq_eq_re_inner] using h.symm
  · exact L2.integrable_inner u u

/-- The zero-order Fourier norm is the exact physical kinetic energy. -/
theorem wholeSq_zero (u : Field (euclidean d)) :
    wholeSq d 0 u = ENNReal.ofReal (‖u‖^2) := by
  unfold wholeSq
  simp only [pow_zero, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (sq_integrable (wholeFourier d u))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    complex_energy, wholeFourier_norm]

/-- First-derivative density equality and finite integration, without an
assumed high Sobolev norm or a change of trajectory. -/
theorem wholeSq_two_of_weakGradient
    (u : Field (euclidean d)) (v : Vec d → Vec d)
    (g : Fin d → Vec d → Vec d) (G : Fin d → Field (euclidean d))
    (hu : (fun x => u x) =ᵐ[volume] v)
    (hG : ∀ i, (fun x => G i x) =ᵐ[volume] g i)
    (hweak : weakGradient (euclidean d) v g) :
    wholeSq d 2 u = ENNReal.ofReal (∫ x : Vec d, ∑ i, ‖g i x‖^2) := by
  have hd : (fun ξ : Vec d => ∑ i : Fin d, ‖wholeFourier d (G i) ξ‖^2) =ᵐ[volume]
      (fun ξ : Vec d => (2 * Real.pi * ‖ξ‖)^2 * ‖wholeFourier d u ξ‖^2) := by
    filter_upwards [weakGradient_fourier_ae u v g G hu hG hweak] with ξ hξ
    calc
      (∑ i : Fin d, ‖wholeFourier d (G i) ξ‖^2) =
          ∑ i : Fin d, (2 * Real.pi)^2 * (ξ i)^2 * ‖wholeFourier d u ξ‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hξ i]
        have he : inner ℝ ξ (EuclideanSpace.single i 1) = ξ i := by
          simpa only [EuclideanSpace.basisFun_apply] using
            EuclideanSpace.inner_basisFun_real (Fin d) ξ i
        rw [he]
        exact multiplier_norm_sq (ξ i) (wholeFourier d u ξ)
      _ = (2 * Real.pi)^2 * (∑ i : Fin d, (ξ i)^2) * ‖wholeFourier d u ξ‖^2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by
        rw [← EuclideanSpace.real_norm_sq_eq ξ]
        ring
  have hf : Integrable (fun ξ : Vec d => ∑ i : Fin d, ‖wholeFourier d (G i) ξ‖^2) volume :=
    integrable_finsetSum Finset.univ (fun i _ => sq_integrable (wholeFourier d (G i)))
  have hp : (fun x : Vec d => ∑ i : Fin d, ‖G i x‖^2) =ᵐ[volume]
      (fun x : Vec d => ∑ i : Fin d, ‖g i x‖^2) := by
    filter_upwards [ae_all_iff.mpr hG] with x hx
    exact Finset.sum_congr rfl (fun i _ => by rw [hx i])
  have hgInt (i : Fin d) : Integrable (fun x : Vec d => ‖G i x‖^2) volume := sq_integrable (G i)
  have eq : (∫ ξ : Vec d, ∑ i : Fin d, ‖wholeFourier d (G i) ξ‖^2) =
      ∫ x : Vec d, ∑ i : Fin d, ‖g i x‖^2 := by
    calc
      _ = ∑ i : Fin d, ∫ ξ : Vec d, ‖wholeFourier d (G i) ξ‖^2 := by
        exact integral_finsetSum Finset.univ (fun i _ => sq_integrable (wholeFourier d (G i)))
      _ = ∑ i : Fin d, ‖G i‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [complex_energy, wholeFourier_norm]
      _ = ∫ x : Vec d, ∑ i : Fin d, ‖G i x‖^2 := by
        rw [integral_finsetSum Finset.univ (fun i _ => hgInt i)]
        exact Finset.sum_congr rfl (fun i _ => (real_energy (G i)).symm)
      _ = _ := integral_congr_ae hp
  unfold wholeSq
  calc
    _ = ∫⁻ ξ : Vec d, ENNReal.ofReal (∑ i : Fin d, ‖wholeFourier d (G i) ξ‖^2) :=
      lintegral_congr_ae (hd.symm.fun_comp ENNReal.ofReal)
    _ = ENNReal.ofReal (∫ ξ : Vec d, ∑ i : Fin d, ‖wholeFourier d (G i) ξ‖^2) :=
      (ofReal_integral_eq_lintegral_ofReal hf
        (Filter.Eventually.of_forall (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))).symm
    _ = _ := congrArg ENNReal.ofReal eq

/-- Calibration is now a theorem candidate on the original native weak
trajectory, not an external analytical premise. -/
theorem gradientCalibration (d : ℕ) (ν : ℝ) : GradientCalibration d ν := by
  intro a p
  filter_upwards [p.2.gradient, ae_restrict_mem measurableSet_Ici] with t ht ht0
  let G : Fin d → Field (euclidean d) := fun i => (ht.1 i).toLp (p.2.grad t i)
  have hu : (fun x => p.1 t x) =ᵐ[volume] p.2.raw t := p.2.represents t ht0
  have hG (i : Fin d) : (fun x => G i x) =ᵐ[volume] p.2.grad t i :=
    (ht.1 i).coeFn_toLp
  exact (wholeSq_two_of_weakGradient (p.1 t) (p.2.raw t)
    (p.2.grad t) G hu hG ht.2).le

theorem QFA4_OPERATOR {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (a : Field (euclidean 4)) :
    Q (euclidean 4) (wholeSq 4 2) ν T a ≤
      ENNReal.ofReal (‖a‖^2 / (2*ν*T)) :=
  QFA4_operator_of_gradientCalibration hν hT (gradientCalibration 4 ν) a

/-- Exact O1 admission instance in dimension four, with no supplied
Fourier or gradient calibration. Positive D and nu are theorem binders. -/
theorem QFA4_GGH_DIMENSIONAL_ADMISSION {D ν : ℝ}
    (hD : 0 < D) (hν : 0 < ν) :
    HilbertAdmission (euclidean 4) (wholeSq 4 2) D ν := by
  intro a _
  let T : ℝ := 2*D^2*‖a‖^2/ν^3 + 1
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, (QFA4_OPERATOR hν hT a).trans_lt ?_⟩
  unfold criticalThreshold
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  apply (div_lt_iff₀ (by positivity : 0 < 2*ν*T)).mpr
  have eq : (ν / (2 * D))^2 * (2*ν*T) =
      ‖a‖^2 + ν^3 / (2*D^2) := by
    dsimp [T]
    field_simp [hD.ne', hν.ne'] <;> ring
  rw [eq]
  exact lt_add_of_pos_right _ (by positivity)

#check @wholeSq_zero
#check @gradientCalibration
#check @QFA4_OPERATOR
#check @QFA4_GGH_DIMENSIONAL_ADMISSION

end
end AttackOnStokes.Bridges.QFAAdmissionGradient