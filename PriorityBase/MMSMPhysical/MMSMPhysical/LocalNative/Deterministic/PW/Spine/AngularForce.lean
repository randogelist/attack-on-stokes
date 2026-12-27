import MMSMPhysical.LocalNative.Deterministic.PW.Spine.AngularSymbol
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.PressureMoments

/-! Invert each term of the projected equation separately. Divergence
eliminates the extra term in the derivative of the ordered product. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

open PressureSpatial
namespace ForceInverse
local notation "X" => Euclidean.Space d

structure Rapid (f : X → ℂ) : Prop where
  int : Integrable f
  moments : ∀ n : ℕ, Integrable (fun k => ‖k‖ ^ n * ‖f k‖)

private theorem weighted_norm (n : ℕ) (k : Euclidean.Space d) (z : ℂ) :
    ‖‖k‖ ^ n • z‖ = ‖k‖ ^ n * ‖z‖ :=
  (norm_smul (‖k‖ ^ n) z).trans
    (congrArg (fun r : ℝ => r * ‖z‖) (Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) n)))

variable {f g : Euclidean.Space d → ℂ}

theorem rapid (h : ∀ n : ℕ, Integrable (fun k => ‖k‖ ^ n • f k)) : Rapid f := by
  refine ⟨by simpa only [pow_zero,one_smul] using h 0,?_⟩
  intro n
  apply (h n).norm.congr
  exact .of_forall fun k => weighted_norm n k (f k)

theorem raw_rapid (hd : 2 ≤ d) {x : (angular d).X} (hx : x ∈ (angular d).smoothCore)
    (i : Fin d) : Rapid (Cycles.raw x i) := by
  have hm := coeff_moments hd hx i
  refine ⟨?_,hm⟩
  apply (integrable_norm_iff (Cycles.raw_meas x i).aestronglyMeasurable).mp
  have h0 := hm 0
  simp only [pow_zero,one_mul] at h0
  exact h0

theorem Rapid.step (h : Rapid f) (a : X) : Rapid (symbol a f) := by
  have hc : Continuous (fun k : X =>
      (inner ℝ a ((2 * Real.pi) • k) : ℂ) * Complex.I) := by fun_prop
  have hm : AEStronglyMeasurable (symbol a f) volume :=
    hc.aestronglyMeasurable.mul h.int.aestronglyMeasurable
  apply rapid
  intro n
  have hme : AEStronglyMeasurable (fun k => ‖k‖ ^ n • symbol a f k) volume :=
    (measurable_id.norm.pow_const n).aestronglyMeasurable.smul hm
  apply ((h.moments (n+1)).const_mul (‖a‖ * ‖2 * Real.pi‖)).mono' hme
  filter_upwards with k
  change ‖‖k‖ ^ n • symbol a f k‖ ≤ ‖a‖ * ‖2 * Real.pi‖ * (‖k‖ ^ (n+1) * ‖f k‖)
  rw [weighted_norm n k (symbol a f k), symbol, norm_mul, norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real]
  have hi := norm_inner_le_norm (𝕜 := ℝ) a ((2 * Real.pi) • k)
  rw [norm_smul] at hi
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg (f k)))
    (pow_nonneg (norm_nonneg k) n)).trans_eq ?_
  rw [pow_succ]
  ring

def value (f : X → ℂ) (x : X) := (𝓕⁻ f x).re

theorem Rapid.diff (h : Rapid f) (x a : X) :
    fderiv ℝ (value f) x a = value (symbol a f) x := by
  have hh := Complex.reCLM.hasFDerivAt.comp x
    (((PressureSpatial.inverse_smooth h.moments).differentiable (by simp) x).hasFDerivAt)
  have he := congrArg (fun A : X →L[ℝ] ℝ => A a) hh.fderiv
  change fderiv ℝ (value f) x a = (fderiv ℝ (𝓕⁻ f) x a).re at he
  have h₁ : Integrable (fun k => ‖k‖ * ‖f k‖) := by simpa only [pow_one] using h.moments 1
  rw [Solenoidal.directional h.int h₁] at he
  exact he

theorem pair_value {v : Euclidean.Field d} (hv : RegularSlice v) (i j : Fin d) :
    value (pairMode v i j) = fun x => v x i * v x j := by
  let F (x : X) := ((v x i * v x j : ℝ) : ℂ)
  have hc : Continuous F := by
    exact Complex.continuous_ofReal.comp
      (((PiLp.continuous_apply 2 _ i).comp hv.smooth.continuous).mul
       ((PiLp.continuous_apply 2 _ j).comp hv.smooth.continuous))
  have hi : Integrable F := by
    apply ((hv.finite i).integrable_mul (hv.finite j)).congr
    exact .of_forall fun x => (Complex.ofReal_mul (v x i) (v x j)).symm
  have he : 𝓕⁻ (𝓕 F) = F := hc.fourierInv_fourier_eq hi (rapid (pairMoments hv i j)).int
  funext x
  exact congrArg Complex.re (congrFun he x)

theorem component_deriv {v : Euclidean.Field d} (hv : ContDiff ℝ ∞ v) (i : Fin d) (x a : X) :
    fderiv ℝ (fun y => v y i) x a = fderiv ℝ v x a i := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  exact congrArg (fun A : X →L[ℝ] ℝ => A a)
    (L.hasFDerivAt.comp x ((hv.differentiable (by simp) x).hasFDerivAt)).fderiv

theorem advection {v : Euclidean.Field d} (hv : RegularSlice v) (x : X) (i : Fin d) :
    (∑ j, value (symbol (Euclidean.basis j) (pairMode v j i)) x) = advect v x i := by
  have hc (l : Fin d) : DifferentiableAt ℝ (fun y => v y l) x :=
    (EuclideanSpace.proj l : X →L[ℝ] ℝ).differentiableAt.comp x
      (hv.smooth.differentiable (by simp) x)
  have he (j : Fin d) : value (symbol (Euclidean.basis j) (pairMode v j i)) x =
      v x j * Euclidean.spatialDerivative v j x i +
        Euclidean.spatialDerivative v j x j * v x i := by
    rw [← (rapid (pairMoments hv j i)).diff, pair_value hv]
    rw [fderiv_fun_mul (hc j) (hc i),ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,component_deriv hv.smooth,component_deriv hv.smooth]
    unfold Euclidean.spatialDerivative
    ring
  have split : (∑ j, v x j • Euclidean.basis j) = v x := by
    apply PiLp.ext
    intro k
    change (EuclideanSpace.proj k : X →L[ℝ] ℝ)
      (∑ j, v x j • Euclidean.basis j) = v x k
    rw [map_sum]
    simp [Euclidean.basis]
  simp_rw [he]
  have hz : (∑ j, Euclidean.spatialDerivative v j x j) = 0 := hv.div x
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hz,zero_mul,add_zero]
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := congrArg (fun y => L (fderiv ℝ v x y)) split
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h

theorem diffusion (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (x : X) (i : Fin d) :
    (∑ j, value (symbol (Euclidean.basis j) (symbol (Euclidean.basis j) (Cycles.raw z i))) x) =
      Euclidean.laplacian (wholeVelocity z) x i := by
  let v := wholeVelocity z
  have hv : ContDiff ℝ ∞ v := Solenoidal.smooth hd hz
  change _ = (EuclideanSpace.proj i : X →L[ℝ] ℝ)
    (∑ j, Euclidean.spatialDerivative (Euclidean.spatialDerivative v j) j x)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let a := Euclidean.basis j
  have h₀ : value (Cycles.raw z i) = fun y => v y i := rfl
  have h₁ : value (symbol a (Cycles.raw z i)) = fun y => Euclidean.spatialDerivative v j y i := by
    funext y
    rw [← (raw_rapid hd hz i).diff y a, h₀, component_deriv hv] <;> rfl
  have hv' : ContDiff ℝ ∞ (Euclidean.spatialDerivative v j) :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  rw [← ((raw_rapid hd hz i).step a).diff x a, h₁, component_deriv hv'] <;> rfl

theorem value_add (hf : Integrable f) (hg : Integrable g) (x : X) :
    value (fun k => f k + g k) x = value f x + value g x := by
  simp only [value,Real.fourierInv_eq_fourier_neg,Real.fourier_eq,smul_add]
  rw [integral_add ((Real.fourierIntegral_convergent_iff (-x)).2 hf)
    ((Real.fourierIntegral_convergent_iff (-x)).2 hg),Complex.add_re]

theorem value_sum (F : Fin d → X → ℂ) (hF : ∀ i, Integrable (F i)) (x : X) :
    value (fun k => ∑ i, F i k) x = ∑ i, value (F i) x := by
  simp only [value,Real.fourierInv_eq_fourier_neg,Real.fourier_eq,Finset.smul_sum]
  rw [integral_finsetSum Finset.univ
    (fun i _ => (Real.fourierIntegral_convergent_iff (-x)).2 (hF i)),Complex.re_sum]

theorem value_mul (c : ℝ) (f : X → ℂ) (x : X) :
    value (fun k => (c : ℂ) * f k) x = c * value f x := by
  simp only [value,Real.fourierInv_eq',smul_eq_mul]
  have e (k : X) (r : ℂ) : r * ((c : ℂ) * f k) = (c : ℂ) * (r * f k) := mul_left_comm _ _ _
  simp_rw [e]
  rw [integral_const_mul,Complex.re_ofReal_mul]

end ForceInverse

open ForceInverse

def AngularForce (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) : Prop :=
  ∀ x ∈ (angular d).smoothCore, ∀ w ∈ (angular d).smoothCore,
    twice (angular d) w = timeRHS (WP d hd) ν x →
      wholeVelocity w = snapshotForce ν.val (wholeVelocity x)

theorem native_angularForce (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    AngularForce d hd ν := by
  intro z hz w hw he
  have hr := core_regular hd hz
  funext x
  apply PiLp.ext
  intro i
  let A (j : Fin d) := symbol (Euclidean.basis j) (pairMode (wholeVelocity z) j i)
  let B (j : Fin d) := symbol (Euclidean.basis j) (symbol (Euclidean.basis j) (Cycles.raw z i))
  let G := symbol (Euclidean.basis i) (pressureModes (wholeVelocity z))
  have hi (j : Fin d) : Integrable (A j) :=
    ((rapid (pairMoments hr j i)).step (Euclidean.basis j)).int
  have hj (j : Fin d) : Integrable (B j) :=
    (((raw_rapid hd hz i).step (Euclidean.basis j)).step (Euclidean.basis j)).int
  have hg := rapid (pressureMoments hr)
  have hG : Integrable G := (hg.step (Euclidean.basis i)).int
  have hA : Integrable (fun k => ∑ j, A j k) :=
    integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hm : (fun k => Cycles.raw w i k + (∑ j, A j k) + G k) =ᵐ[volume]
      (fun k => (ν.val : ℂ) * (∑ j, B j k)) :=
    angular_symbol hd ν hz hw he i
  have eq : value (fun k => Cycles.raw w i k + (∑ j, A j k) + G k) x =
      value (fun k => (ν.val : ℂ) * (∑ j, B j k)) x :=
    congrArg Complex.re (Real.fourierInv_congr_ae hm x)
  have hs : Integrable (fun k => Cycles.raw w i k + ∑ j, A j k) :=
    (raw_rapid hd hw i).int.add hA
  rw [value_add hs hG, value_add (raw_rapid hd hw i).int hA, value_sum A hi,
    value_mul ν.val (fun k => ∑ j, B j k) x, value_sum B hj] at eq
  have adv : (∑ j, value (A j) x) = advect (wholeVelocity z) x i := advection hr x i
  have lap : (∑ j, value (B j) x) = Euclidean.laplacian (wholeVelocity z) x i :=
    diffusion hd hz x i
  have grad : value G x = Euclidean.gradient (snapshotPressure (wholeVelocity z)) x i :=
    (hg.diff x (Euclidean.basis i)).symm
  rw [adv,lap,grad] at eq
  change value (Cycles.raw w i) x =
    ν.val * Euclidean.laplacian (wholeVelocity z) x i - advect (wholeVelocity z) x i -
      Euclidean.gradient (snapshotPressure (wholeVelocity z)) x i
  rw [← eq]
  abel

end MMSMPhysical.LocalNative.Deterministic.PW
end
