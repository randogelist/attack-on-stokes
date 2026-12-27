import MMSMPhysical.LocalNative.Deterministic.PW.Spine.WholeDensity
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Green

/-!
W01. For a fixed compact test φ, vary its translation to detect the L¹
product of the unknown Fourier coefficient and the transform of Δφ.
Strip off the Laplace symbol away from zero, then use Plancherel again.
Each probe has its own exceptional set.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology FourierTransform ComplexConjugate Real SchwartzMap LineDeriv
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 160000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open AttackOnStokes.Bridges.EuclideanSobolev CompactTests
variable {d : ℕ}
local notation "X" => Euclidean.Space d

namespace Liouville

def probe {φ : X → ℝ} (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) : 𝓢(X,ℂ) :=
  (show HasCompactSupport (Complex.ofRealCLM ∘ φ) from k.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp h)

def lap (ψ : 𝓢(X,ℂ)) : 𝓢(X,ℂ) :=
  ∑ i : Fin d, ∂_{Euclidean.basis i} (∂_{Euclidean.basis i} ψ)

theorem lap_regular {φ : X → ℝ} (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    Continuous (scalarLap φ) ∧ HasCompactSupport (scalarLap φ) := by
  let g (i : Fin d) := Green.D i (Green.D i φ)
  have hc : ContDiff ℝ ∞ (fun x => ∑ i, g i x) :=
    ContDiff.sum (fun i _ => Green.smooth (Green.smooth h i) i)
  refine ⟨hc.continuous,?_⟩
  have hk (s : Finset (Fin d)) : HasCompactSupport (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact HasCompactSupport.zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (Green.compact (Green.compact k i) i).add ih
  have he : scalarLap φ = ∑ i, g i := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact hk _

theorem derivative {φ : X → ℝ} {ψ : 𝓢(X,ℂ)} (h : ContDiff ℝ ∞ φ)
    (e : ∀ x, ψ x = (φ x : ℂ)) (i : Fin d) (x : X) :
    (∂_{Euclidean.basis i} ψ) x = (Green.D i φ x : ℂ) := by
  have he : (ψ : X → ℂ) = Complex.ofRealCLM ∘ φ := funext e
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,he]
  exact congrArg (fun A : X →L[ℝ] ℂ => A (Euclidean.basis i))
    (Complex.ofRealCLM.hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt).fderiv

theorem lap_apply {φ : X → ℝ} (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (x : X) :
    lap (probe h k) x = (scalarLap φ x : ℂ) := by
  rw [lap,sum_apply,scalarLap,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact derivative (Green.smooth h i)
    (derivative (ψ := probe h k) h (fun _ => rfl) i) i x

def factor (k : X) : ℂ := (2 * (π : ℂ) * Complex.I)^2 * ((‖k‖ ^ 2 : ℝ) : ℂ)

theorem factor_ne {k : X} (hk : k ≠ 0) : factor k ≠ 0 := by
  have hp : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact mul_ne_zero (pow_ne_zero _ hp)
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)))

theorem multiplier (ψ : 𝓢(X,ℂ)) (k : X) : (𝓕 (lap ψ)) k = factor k * (𝓕 ψ) k := by
  have hd (p : 𝓢(X,ℂ)) (i : Fin d) : (𝓕 (∂_{Euclidean.basis i} p)) k =
      (2 * (π : ℂ) * Complex.I) * ((k i : ℂ) * (𝓕 p) k) := by
    have hg : (fun y : X => inner ℝ y (Euclidean.basis i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (Euclidean.basis i)).hasTemperateGrowth
    rw [SchwartzMap.fourier_lineDerivOp_eq,smul_apply,SchwartzMap.smulLeftCLM_apply_apply hg]
    change (2 * (π : ℂ) * Complex.I) * (inner ℝ k (Euclidean.basis i) • (𝓕 p) k) = _
    simp [Complex.real_smul, Euclidean.basis, EuclideanSpace.inner_single_right]
  change SchwartzMap.fourierTransformCLM ℂ (lap ψ) k = _
  rw [lap,map_sum,sum_apply,factor,EuclideanSpace.real_norm_sq_eq,
    Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [SchwartzMap.fourierTransformCLM_apply,hd,hd,Complex.ofReal_pow]
  ring

theorem pairing {f φ : X → ℝ} (hf : MemLp f 2 volume) (hφ : MemLp φ 2 volume)
    (g : Scalar d) (hg : (g : X → ℂ) =ᵐ[volume] (Complex.ofRealCLM ∘ f))
    (ψ : 𝓢(X,ℂ)) (he : ∀ x, ψ x = (φ x : ℂ)) :
    (∫ k, (𝓕 ψ) k * conj ((𝓕 g) k)) = ((∫ x, φ x * f x : ℝ) : ℂ) := by
  have hp := Lp.inner_fourier_eq g (ψ.toLp 2 volume)
  rw [SchwartzMap.toLp_fourier_eq,L2.inner_def,L2.inner_def] at hp
  refine Eq.trans (integral_congr_ae ?_) (hp.trans ?_)
  · filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume] with k hk
    rw [RCLike.inner_apply,hk]
  · refine Eq.trans (integral_congr_ae ?_) (Complex.ofRealCLM.integral_comp_comm (hφ.integrable_mul hf))
    filter_upwards [ψ.coeFn_toLp 2 volume,hg] with x hx h
    change g x = (f x : ℂ) at h
    rw [RCLike.inner_apply,hx,h,he,Complex.conj_ofReal]
    change _ = ((φ x * f x : ℝ) : ℂ)
    rw [Complex.ofReal_mul]

theorem injective {v : X → ℂ} (hv : Integrable v) (hz : ∀ a, (𝓕⁻ v) a = 0) :
    ∀ᵐ k ∂volume, v k = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hv.locallyIntegrable
  intro φ h k
  have e := inverse_pairing hv (𝓕 (probe h k))
  rw [fourierInv_fourier_eq] at e
  simp_rw [hz,smul_zero,integral_zero] at e
  change (∫ x, (φ x : ℂ) * v x) = 0 at e
  simpa only [Complex.real_smul,smul_eq_mul] using e

private theorem translate_fourier (f : X → ℂ) (a k : X) :
    𝓕 (fun y => f (y+a)) k =
      Complex.exp (((2 * Real.pi * inner ℝ k a : ℝ) : ℂ) * Complex.I) * 𝓕 f k := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  let g (y : X) := Complex.exp (((2 * Real.pi * inner ℝ k a : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((-2 * Real.pi * inner ℝ y k : ℝ) : ℂ) * Complex.I) • f y)
  change _ = ∫ y, g y
  rw [← integral_add_right_eq_self g a]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [g, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add, inner_add_left, real_inner_comm a k]
  congr 2
  push_cast
  ring

theorem shift_compact {φ : X → ℝ} (k : HasCompactSupport φ) (a : X) :
    HasCompactSupport (fun y => φ (y+a)) := by
  have hc : IsCompact (tsupport φ) := k
  apply HasCompactSupport.of_support_subset_isCompact
    (hc.image (show Continuous (fun x : X => x-a) from continuous_id.sub continuous_const))
  intro x hx
  refine ⟨x+a,?_,add_sub_cancel_right x a⟩
  by_contra hn
  exact hx (image_eq_zero_of_notMem_tsupport hn)

theorem shift_lap {φ : X → ℝ} (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    (a s : X) (ha : ContDiff ℝ ∞ (fun x => φ (x+a)))
    (ka : HasCompactSupport (fun x => φ (x+a))) :
    (𝓕 (lap (probe ha ka))) s =
      Complex.exp (((2 * π * inner ℝ s a : ℝ) : ℂ) * Complex.I) * (𝓕 (lap (probe h k))) s := by
  have e : (𝓕 (probe ha ka)) s =
      Complex.exp (((2 * π * inner ℝ s a : ℝ) : ℂ) * Complex.I) * (𝓕 (probe h k)) s :=
    translate_fourier (probe h k : X → ℂ) a s
  rw [multiplier,multiplier,e]
  ring

end Liouville

open Liouville

theorem scalarLiouville (hd : 2 ≤ d) : CompactTests.ScalarLiouville d := by
  intro f hf annihilate
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hm : MemLp (Complex.ofRealCLM ∘ f) 2 volume := hf.continuousLinearMap_comp Complex.ofRealCLM
  let g : Scalar d := hm.toLp (Complex.ofRealCLM ∘ f)
  have hg : (g : X → ℂ) =ᵐ[volume] (Complex.ofRealCLM ∘ f) := hm.coeFn_toLp
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrable (by norm_num))
  intro φ h k
  let ψ := probe h k
  let v (s : X) := (𝓕 (lap ψ)) s * conj ((𝓕 g) s)
  have hv : Integrable v := by
    have hc : MemLp (fun s => conj ((𝓕 g) s)) 2 volume :=
      (Lp.memLp (𝓕 g)).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
    exact ((𝓕 (lap ψ)).memLp 2 volume).integrable_mul hc
  have hz : ∀ a, (𝓕⁻ v) a = 0 := by
    intro a
    have ha : ContDiff ℝ ∞ (fun x => φ (x+a)) := h.comp (contDiff_id.add contDiff_const)
    have ka := shift_compact k a
    obtain ⟨cl,kl⟩ := lap_regular ha ka
    have hp := pairing hf (cl.memLp_of_hasCompactSupport kl) g hg
      (lap (probe ha ka)) (lap_apply ha ka)
    rw [annihilate _ ha ka cl kl,Complex.ofReal_zero] at hp
    rw [Real.fourierInv_eq']
    refine Eq.trans (integral_congr_ae ?_) hp
    filter_upwards with s
    rw [shift_lap h k a s ha ka,smul_eq_mul]
    exact (mul_assoc _ ((𝓕 (lap ψ)) s) (conj ((𝓕 g) s))).symm
  have hv0 := Liouville.injective hv hz
  have hn : ∀ᵐ s : X ∂volume, s ≠ 0 := (volume : Measure X).ae_ne 0
  have hu : (∫ s, (𝓕 ψ) s * conj ((𝓕 g) s)) = 0 := by
    have h₀ : (∫ _ : X, (0 : ℂ)) = 0 := by simp
    refine Eq.trans (integral_congr_ae ?_) h₀
    filter_upwards [hv0,hn] with s hs hne
    change (𝓕 (lap ψ)) s * conj ((𝓕 g) s) = 0 at hs
    rw [multiplier,mul_assoc] at hs
    exact (mul_eq_zero.mp hs).resolve_left (factor_ne hne)
  have hp := pairing hf (h.continuous.memLp_of_hasCompactSupport k) g hg ψ (fun _ => rfl)
  rw [hp] at hu
  simpa only [smul_eq_mul] using Complex.ofReal_eq_zero.mp hu

end MMSMPhysical.LocalNative.Deterministic.PW
end
