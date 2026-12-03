import PriorityIdentities.FouriermanEuclideanFlux
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace Mejor.Fourierman
open FourierTransform MeasureTheory
open scoped FourierTransform SchwartzMap LineDeriv ContDiff
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Plancherel transform of a physical directional derivative for finite-energy
fields, in every finite space dimension. -/
theorem fourierman_euclidean_physical_derivative (u : X → E) (e : X)
    (hu : MemLp u 2 volume) (hd : Differentiable ℝ u)
    (hD : MemLp (fun x => fderiv ℝ u x e) 2 volume) :
    (⇑(𝓕 (hD.toLp _) : Lp E 2 volume)) =ᵐ[volume] fun ξ =>
      ((2 * Real.pi * Complex.I) * (inner ℝ ξ e : ℂ)) • (𝓕 (hu.toLp u) : Lp E 2 volume) ξ := by
  let U := hu.toLp u
  let D := hD.toLp _
  have weak : (D : 𝓢'(X, E)) = ∂_{e} (U : 𝓢'(X, E)) := by
    apply UniformConvergenceCLM.ext
    intro φ
    rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    have hφ := (∂_{e} φ : 𝓢(X, ℂ)).memLp (p := 2) (μ := volume)
    have hφ₀ := φ.memLp (p := 2) (μ := volume)
    calc
      _ = ∫ x, φ x • fderiv ℝ u x e := by
        apply integral_congr_ae
        filter_upwards [hD.coeFn_toLp] with x hx
        rw [show D x = _ from hx]
      _ = -(∫ x, fderiv ℝ (⇑φ) x e • u x) := by
        apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
        · exact memLp_one_iff_integrable.mp (hu.smul hφ)
        · exact memLp_one_iff_integrable.mp (hD.smul hφ₀)
        · exact memLp_one_iff_integrable.mp (hu.smul hφ₀)
        · exact fun x _ => φ.differentiableAt
        · exact fun x _ => hd x
      _ = _ := by
        apply congrArg Neg.neg
        apply integral_congr_ae
        filter_upwards [hu.coeFn_toLp] with x hx
        rw [show U x = _ from hx]
        rfl
  have h := congrArg 𝓕 weak
  rw [Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at h
  let c : ℂ := 2 * Real.pi * Complex.I
  let m := fun ξ : X => (inner ℝ ξ e : ℂ)
  have hm : m.HasTemperateGrowth := by dsimp [m]; fun_prop
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · apply MeasureTheory.LocallyIntegrable.continuous_smul (by fun_prop)
    exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · intro g hg hc
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : 𝓢(X, ℂ) := hc'.toSchwartzMap hg'
    have hψ (x : X) : ψ x = (g x : ℂ) := rfl
    change ((𝓕 D : Lp E 2 volume) : 𝓢'(X, E)) = c • TemperedDistribution.smulLeftCLM E m ((𝓕 U : Lp E 2 volume) : 𝓢'(X, E)) at h
    have hp := congrArg (fun T : 𝓢'(X, E) => T ψ) h
    change (∫ x, g x • (𝓕 D : Lp E 2 volume) x) = ∫ x, g x • ((c * m x) • (𝓕 U : Lp E 2 volume) x)
    have pair : (∫ x, (g x : ℂ) • (𝓕 D : Lp E 2 volume) x) =
        c • ∫ x, (m x * (g x : ℂ)) • (𝓕 U : Lp E 2 volume) x := by
      simpa only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        SchwartzMap.smulLeftCLM_apply_apply hm, hψ, smul_eq_mul] using hp
    simp_rw [← Complex.coe_smul]
    rw [pair, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_smul]
    congr 1
    ring

/-- The Plancherel transform of the physical coordinate Laplacian. All
integrability hypotheses are on the field and its physical derivatives. -/
theorem fourierman_euclidean_physical_laplacian (u : X → E)
    (hu : MemLp u 2 volume) (hd : Differentiable ℝ u)
    (h₁ : ∀ j : Fin d, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) 2 volume)
    (hd₁ : ∀ j : Fin d, Differentiable ℝ (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)))
    (h₂ : ∀ j : Fin d, MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1)) 2 volume) :
    let D₂ := fun (j : Fin d) x => fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1)
    let L := fun x => ∑ j : Fin d, D₂ j x
    ∃ hL : MemLp L 2 volume, (⇑(𝓕 (hL.toLp L) : Lp E 2 volume)) =ᵐ[volume]
      fun ξ => (-(2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) • (𝓕 (hu.toLp u) : Lp E 2 volume) ξ := by
  intro D₂ L
  let e (j : Fin d) : X := EuclideanSpace.single j 1
  let F (j : Fin d) := (h₂ j).toLp (D₂ j)
  have hsum : (⇑(∑ j, F j)) =ᵐ[volume] L := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ F, ae_all_iff.mpr (fun j => (h₂ j).coeFn_toLp)] with x hx hx'
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hx' j
  have hL : MemLp L 2 volume := (Lp.memLp _).ae_eq hsum
  refine ⟨hL, ?_⟩
  have heq : hL.toLp L = ∑ j, F j := Lp.ext (hL.coeFn_toLp.trans hsum.symm)
  rw [heq, fourier_sum]
  have first := ae_all_iff.mpr (fun j => fourierman_euclidean_physical_derivative u (e j) hu hd (h₁ j))
  have second := ae_all_iff.mpr (fun j => fourierman_euclidean_physical_derivative _ (e j) (h₁ j) (hd₁ j) (h₂ j))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => (𝓕 (F j) : Lp E 2 volume)), first, second] with ξ hξ h₁ξ h₂ξ
  rw [hξ, Finset.sum_apply]
  change ∑ j, (𝓕 (F j) : Lp E 2 volume) ξ = _
  have each (j : Fin d) : (𝓕 (F j) : Lp E 2 volume) ξ =
      (-(2 * Real.pi * ξ j) ^ 2 : ℝ) • (𝓕 (hu.toLp u) : Lp E 2 volume) ξ := by
    rw [show (𝓕 (F j) : Lp E 2 volume) ξ = _ from h₂ξ j, h₁ξ j, smul_smul]
    rw [← Complex.coe_smul]
    congr 1
    simp [e, EuclideanSpace.inner_single_right, pow_two]
    ring_nf
    simp
  simp only [each, ← Finset.sum_smul]
  congr 1
  simp only [mul_pow, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [EuclideanSpace.real_norm_sq_eq]

/-- Complex linear maps on field values commute with the Plancherel transform. -/
private theorem restart_plancherel_comp {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (A : E →L[ℂ] G) (U : Lp E 2 (volume : Measure X)) :
    𝓕 (A.compLp U) = A.compLp (𝓕 U : Lp E 2 volume) := by
  have pair (f : Lp E 2 (volume : Measure X)) (ψ : 𝓢(X, ℂ)) :
      ((A.compLp f : Lp G 2 volume) : 𝓢'(X, G)) ψ = A ((f : 𝓢'(X, E)) ψ) := by
    simp only [Lp.toTemperedDistribution_apply]
    have hi : Integrable (fun x => ψ x • f x) := memLp_one_iff_integrable.mp ((Lp.memLp f).smul (ψ.memLp (p := 2)))
    rw [← A.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLp f] with x hx
    rw [hx, map_smul]
  have eqdist : ((𝓕 (A.compLp U) : Lp G 2 volume) : 𝓢'(X, G)) =
      ((A.compLp (𝓕 U : Lp E 2 volume) : Lp G 2 volume) : 𝓢'(X, G)) := by
    apply UniformConvergenceCLM.ext
    intro ψ
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply, pair, pair,
      ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · intro g hg hc
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : 𝓢(X, ℂ) := hc'.toSchwartzMap hg'
    have hψ (x : X) : ψ x = (g x : ℂ) := rfl
    have hp := congrArg (fun T : 𝓢'(X, G) => T ψ) eqdist
    simpa only [Lp.toTemperedDistribution_apply, hψ, Complex.coe_smul] using hp

local notation "V" => EuclideanSpace ℂ (Fin d)

private theorem restart_plancherel_coordinate (g : X → V) (hG : MemLp g 2 volume) (i j : Fin d)
    (hd : Differentiable ℝ (fun x => g x j))
    (hH : MemLp (fun x => fderiv ℝ (fun y => g y j) x (EuclideanSpace.single i 1)) 2 volume) :
    ∀ᵐ ξ ∂volume, (𝓕 (hH.toLp _) : Lp ℂ 2 volume) ξ =
      (2 * Real.pi * Complex.I) * (ξ i : ℂ) * ((𝓕 (hG.toLp _) : Lp V 2 volume) ξ j) := by
  let A (k : Fin d) : V →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) k
  let U := hG.toLp g
  have hi : MemLp (fun x => g x j) 2 volume := hG.continuousLinearMap_comp (A j)
  have hid : hi.toLp _ = (A j).compLp U := by
    apply Lp.ext
    filter_upwards [hi.coeFn_toLp, (A j).coeFn_compLp U, hG.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, show U x = _ from h₃]; rfl
  have h := fourierman_euclidean_physical_derivative _ (EuclideanSpace.single i 1) hi hd hH
  rw [hid, restart_plancherel_comp] at h
  filter_upwards [h, (A j).coeFn_compLp (𝓕 U : Lp V 2 volume)] with ξ hx hξ
  simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial, hξ, A, PiLp.proj_apply, smul_eq_mul] using hx

/-- Leray projection eliminates the physical pressure gradient on the whole
space. The finite-energy assumptions concern derivatives, so adding a
constant to pressure does not affect the result. -/
theorem fourierman_euclidean_pressure_projection (p : X → ℂ) (hp : ContDiff ℝ 2 p)
    (g : X → V) (hg : ∀ x j, g x j = fderiv ℝ p x (EuclideanSpace.single j 1))
    (hG : MemLp g 2 volume)
    (hH : ∀ i j : Fin d, MemLp (fun x => fderiv ℝ (fun y => g y j) x (EuclideanSpace.single i 1)) 2 volume) :
    ∀ᵐ ξ ∂volume, (ℂ ∙ fouriermanWave ξ.ofLp)ᗮ.starProjection ((𝓕 (hG.toLp g) : Lp V 2 volume) ξ) = 0 := by
  let e (i : Fin d) : X := EuclideanSpace.single i 1
  let U := hG.toLp g
  let H (i j : Fin d) (x : X) := fderiv ℝ (fun y => g y j) x (e i)
  have hc : Differentiable ℝ (fderiv ℝ p) := (hp.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hj (j : Fin d) : (fun y => g y j) = (ContinuousLinearMap.apply ℝ ℂ (e j)) ∘ (fderiv ℝ p) := funext (fun x => hg x j)
  have hd (j : Fin d) : Differentiable ℝ (fun y => g y j) := by
    rw [hj]; exact (ContinuousLinearMap.apply ℝ ℂ (e j)).differentiable.comp hc
  have mixed (i j : Fin d) : H i j = H j i := by
    funext x
    dsimp only [H]
    rw [hj j, hj i, fderiv_comp _ (ContinuousLinearMap.differentiableAt _) (hc x),
      fderiv_comp _ (ContinuousLinearMap.differentiableAt _) (hc x)]
    simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hp.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  let M (i j : Fin d) := (hH i j).toLp (H i j)
  have symmM (i j : Fin d) : M i j = M j i := by
    apply Lp.ext
    calc
      ⇑(M i j) =ᵐ[volume] H i j := (hH i j).coeFn_toLp
      _ = H j i := mixed i j
      _ =ᵐ[volume] ⇑(M j i) := (hH j i).coeFn_toLp.symm
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
    restart_plancherel_coordinate g hG i j (hd j) (hH i j)))
  cases isEmpty_or_nonempty (Fin d) with
  | inl h => exact Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _
  | inr h =>
    let : Nonempty (Fin d) := h
    have hz : ∀ᵐ ξ : X ∂volume, ξ ≠ 0 := by simp [ae_iff]
    filter_upwards [hz, hall] with ξ hξ hs
    obtain ⟨i, hi⟩ : ∃ i : Fin d, ξ i ≠ 0 := by
      by_contra! h
      exact hξ (PiLp.ext h)
    let w := fouriermanWave ξ.ofLp
    let v := (𝓕 U : Lp V 2 volume) ξ
    have hw (j : Fin d) : w j = (2 * (Real.pi : ℂ)) * (ξ j : ℂ) := by
      simp [w, fouriermanWave, PiLp.smul_apply, Complex.real_smul]
    have hwi : w i ≠ 0 := by rw [hw]; exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hi)
    apply Submodule.starProjection_orthogonal_apply_eq_zero
    apply Submodule.mem_span_singleton.mpr
    refine ⟨v i / w i, PiLp.ext fun j => ?_⟩
    change v i / w i * w j = v j
    have hsym : (𝓕 (M i j) : Lp ℂ 2 volume) ξ = (𝓕 (M j i) : Lp ℂ 2 volume) ξ := by rw [symmM]
    have hm := (hs i j).symm.trans (hsym.trans (hs j i))
    change (2 * Real.pi * Complex.I) * (ξ i : ℂ) * v j = (2 * Real.pi * Complex.I) * (ξ j : ℂ) * v i at hm
    have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [mul_assoc (2 * Real.pi * Complex.I), mul_assoc (2 * Real.pi * Complex.I)] at hm
    have rel := mul_left_cancel₀ hn hm
    field_simp [hwi]
    rw [hw, hw]
    linear_combination -(2 * (Real.pi : ℂ)) * rel

/-- A divergence-free physical velocity is fixed by the Fourier Leray
projection almost everywhere. -/
theorem fourierman_euclidean_solenoidal (u : X → V) (hu : MemLp u 2 volume)
    (hd : Differentiable ℝ u)
    (hD : ∀ j : Fin d, MemLp (fun x => fderiv ℝ (fun y => u y j) x (EuclideanSpace.single j 1)) 2 volume)
    (hsol : ∀ᵐ x ∂volume, ∑ j : Fin d, fderiv ℝ (fun y => u y j) x (EuclideanSpace.single j 1) = 0) :
    ∀ᵐ ξ ∂volume, (ℂ ∙ fouriermanWave ξ.ofLp)ᗮ.starProjection ((𝓕 (hu.toLp u) : Lp V 2 volume) ξ) =
      (𝓕 (hu.toLp u) : Lp V 2 volume) ξ := by
  let D (j : Fin d) := (hD j).toLp _
  have hz : ∑ j, D j = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ D, ae_all_iff.mpr (fun j => (hD j).coeFn_toLp),
      hsol, Lp.coeFn_zero ℂ 2 (volume : Measure X)] with x hs hc hx hzero
    rw [hs, Finset.sum_apply, hzero, Pi.zero_apply, ← hx]
    exact Finset.sum_congr rfl fun j _ => hc j
  have hf : ∑ j, (𝓕 (D j) : Lp ℂ 2 volume) = 0 := by rw [← fourier_sum, hz, FourierTransform.fourier_zero]
  have hcoord (j : Fin d) : Differentiable ℝ (fun x => u x j) :=
    ((PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).restrictScalars ℝ).differentiable.comp hd
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => (𝓕 (D j) : Lp ℂ 2 volume)),
    Lp.coeFn_zero ℂ 2 (volume : Measure X), ae_all_iff.mpr (fun j => restart_plancherel_coordinate u hu j j
      (hcoord j) (hD j))] with ξ hs hzero hc
  rw [hf, hzero, Pi.zero_apply, Finset.sum_apply] at hs
  let v := (𝓕 (hu.toLp u) : Lp V 2 volume) ξ
  have each (j : Fin d) : (𝓕 (D j) : Lp ℂ 2 volume) ξ =
      Complex.I * (v j * starRingEnd ℂ (fouriermanWave ξ.ofLp j)) := by
    rw [show (𝓕 (D j) : Lp ℂ 2 volume) ξ = _ from hc j]
    change _ = Complex.I * (v j * starRingEnd ℂ ((2 * Real.pi : ℝ) • (ξ j : ℂ)))
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.conj_ofReal]
    dsimp only [v]
    push_cast
    ring
  have h := hs.symm
  simp only [each, ← Finset.mul_sum, mul_eq_zero, Complex.I_ne_zero, false_or] at h
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simpa only [RCLike.inner_apply] using h

private theorem restart_plancherel_integrable (f : X → V) (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    (⇑(𝓕 (h₂.toLp f) : Lp V 2 volume)) =ᵐ[volume] (𝓕 f : X → V) := by
  let L := innerₗ (EuclideanSpace ℝ (Fin d))
  have hc : Continuous (fun p : X × X => L p.1 p.2) := continuous_fst.inner continuous_snd
  have hs : L.flip = L := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    exact real_inner_comm x
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hc hf).locallyIntegrable
  · intro g hg hgcompact
    have hcpt : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcompact.comp_left rfl
    have hdiff : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : 𝓢(X, ℂ) := hcpt.toSchwartzMap hdiff
    have hp (x : X) : ψ x = (g x : ℂ) := rfl
    have h₁ := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L)
      (μ := (volume : Measure X)) (ν := (volume : Measure X)) Real.continuous_fourierChar hc ψ.integrable hf
    rw [hs] at h₁
    change (∫ x, (𝓕 ψ : 𝓢(X, ℂ)) x • f x) = ∫ x, ψ x • (𝓕 f) x at h₁
    have h₂' := congrArg (fun T : 𝓢'(X, V) => T ψ) (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h₂'
    have hrep : (∫ x, (𝓕 ψ : 𝓢(X, ℂ)) x • (h₂.toLp f) x) = ∫ x, (𝓕 ψ : 𝓢(X, ℂ)) x • f x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    simpa only [hp, Complex.coe_smul] using h₂'.symm.trans (hrep.trans h₁)

set_option backward.isDefEq.respectTransparency false in
private theorem restart_hessian_diagonal (u : X → V) (x : X) (h : MemLp (fderiv ℝ (fderiv ℝ u)) 2 volume) :
    MemLp (fun y => (fderiv ℝ (fderiv ℝ u) y x) x) 2 volume := by
  let B : (X →L[ℝ] X →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.apply ℝ V x).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] V) x)
  exact MemLp.continuousLinearMap_comp (𝕜 := ℝ) (E := X →L[ℝ] X →L[ℝ] V) (F := V) h B

set_option maxHeartbeats 1500000 in
/-- The conservative physical momentum equation implies the heat-filtered
Fourier equation used by the measured whole-space restart, at each positive
heat lag and almost every frequency. -/
theorem fourierman_euclidean_physical_momentum (u ut g : X → V) (p : X → ℂ) (ν : ℝ)
    (hu : MemLp u 2 volume) (hut : MemLp ut 2 volume) (hG : MemLp g 2 volume)
    (hcu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 2 p)
    (hg : ∀ x j, g x j = fderiv ℝ p x (EuclideanSpace.single j 1))
    (hH : ∀ i j : Fin d, MemLp (fun x => fderiv ℝ (fun y => g y j) x (EuclideanSpace.single i 1)) 2 volume)
    (hDu : MemLp (fderiv ℝ u) 2 volume) (hDDu : MemLp (fderiv ℝ (fderiv ℝ u)) 2 volume)
    (hf : Integrable (𝓕 (hu.toLp u) : Lp V 2 volume)) {b : ℝ} (hb : 0 < b) :
    let e := fun j : Fin d => (EuclideanSpace.single j 1 : X)
    let L := fun x => ∑ j : Fin d, fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e j)
    let A := fun x => ∑ j : Fin d, fderiv ℝ (fun y => (u y j) • u y) x (e j)
    (∀ᵐ x ∂volume, ∑ j : Fin d, fderiv ℝ (fun y => u y j) x (e j) = 0) →
    (∀ᵐ x ∂volume, ut x + A x + g x = ν • L x) →
    let wave := fun ξ : X => fouriermanWave ξ.ofLp
    ∀ᵐ ξ ∂volume, Real.exp (-b * ‖wave ξ‖ ^ 2) •
        (ℂ ∙ wave ξ)ᗮ.starProjection ((𝓕 (hut.toLp ut) : Lp V 2 volume) ξ) +
      fouriermanHeatL1Bilinear volume wave (by unfold wave fouriermanWave; fun_prop) b hb
        (hf.toL1 _) (hf.toL1 _) ξ =
      Real.exp (-b * ‖wave ξ‖ ^ 2) • ((-(ν * ‖wave ξ‖ ^ 2)) • (𝓕 (hu.toLp u) : Lp V 2 volume) ξ) := by
  intro e L A hdiv hm wave
  have hd : Differentiable ℝ u := hcu.differentiable (by decide)
  have hc := (hcu.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  let eval (j : Fin d) := ContinuousLinearMap.apply ℝ V (e j)
  have h₁ (j : Fin d) : MemLp (fun x => fderiv ℝ u x (e j)) 2 volume := hDu.continuousLinearMap_comp (eval j)
  have hd₁ (j : Fin d) : Differentiable ℝ (fun x => fderiv ℝ u x (e j)) := (eval j).differentiable.comp hc
  have h₂ (j : Fin d) : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e j)) 2 volume := by
    have h := restart_hessian_diagonal u (e j) hDDu
    apply h.ae_eq
    filter_upwards with x
    exact (congrArg (fun T : X →L[ℝ] V => T (e j)) (((eval j).hasFDerivAt.comp x (hc x).hasFDerivAt).fderiv)).symm
  obtain ⟨hL, hLap⟩ := fourierman_euclidean_physical_laplacian u hu hd h₁ hd₁ h₂
  have hA : MemLp A 2 volume := by
    apply (((hL.const_smul ν).sub hut).sub hG).ae_eq
    filter_upwards [hm] with x hx
    change ν • L x - ut x - g x = A x
    rw [← hx]; abel
  have hdiag (j : Fin d) : MemLp (fun x => fderiv ℝ (fun y => u y j) x (e j)) 2 volume := by
    let B := (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).restrictScalars ℝ
    apply ((h₁ j).continuousLinearMap_comp B).ae_eq
    filter_upwards with x
    exact (congrArg (fun T : X →L[ℝ] ℂ => T (e j)) ((B.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv)).symm
  let Ut := hut.toLp ut
  let N := hA.toLp A
  let G := hG.toLp g
  let Δ := hL.toLp L
  have he : Ut + N + G = ν • Δ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Ut + N) G, Lp.coeFn_add Ut N, Lp.coeFn_smul ν Δ,
      hut.coeFn_toLp, hA.coeFn_toLp, hG.coeFn_toLp, hL.coeFn_toLp, hm] with x h₃ h₂ hν ht ha hg' hl hx
    change Δ x = L x at hl
    simpa only [h₃, Pi.add_apply, h₂, hν, Pi.smul_apply, hl, Ut, N, G, ht, ha, hg'] using hx
  let F := (Lp.fourierTransformₗᵢ X V).toContinuousLinearEquiv.toContinuousLinearMap
  have hEq : (𝓕 Ut : Lp V 2 volume) + 𝓕 N + 𝓕 G = ν • (𝓕 Δ : Lp V 2 volume) := by
    change F Ut + F N + F G = ν • F Δ
    rw [← map_add, ← map_add, he, ContinuousLinearMap.map_smul_of_tower]
  have hcu₁ := hcu.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hN := restart_plancherel_integrable A
    (fourierman_euclidean_flux_divergence_integrable u u hcu₁ hcu₁ hu hu hDu hDu) hA
  filter_upwards [Lp.coeFn_add ((𝓕 Ut : Lp V 2 volume) + 𝓕 N) (𝓕 G), Lp.coeFn_add (𝓕 Ut : Lp V 2 volume) (𝓕 N),
    Lp.coeFn_smul ν (𝓕 Δ : Lp V 2 volume), fourierman_euclidean_pressure_projection p hp g hg hG hH,
    fourierman_euclidean_solenoidal u hu hd hdiag hdiv, hLap, hN,
    fourierman_euclidean_physical_divergence u u hu hu hf hf hcu₁ hcu₁ hDu hDu hb] with ξ h₃ h₂ hν hg' hu' hl hn hb'
  let P := (ℂ ∙ wave ξ)ᗮ.starProjection
  have eqv := h₃.symm.trans ((congrArg (fun Z : Lp V 2 (volume : Measure X) => Z ξ) hEq).trans hν)
  simp only [Pi.add_apply, h₂, Pi.smul_apply] at eqv
  have hw : ‖wave ξ‖ = 2 * Real.pi * ‖ξ‖ := by
    rw [fourierman_wave_norm, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg ξ)]
  have heq := congrArg P eqv
  change P ((𝓕 Ut : Lp V 2 volume) ξ + (𝓕 N : Lp V 2 volume) ξ + (𝓕 G : Lp V 2 volume) ξ) =
    P (ν • (𝓕 Δ : Lp V 2 volume) ξ) at heq
  rw [map_add, map_add, show P ((𝓕 G : Lp V 2 volume) ξ) = 0 from hg', add_zero,
    show (𝓕 Δ : Lp V 2 volume) ξ = _ from hl, ← hw, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, show P ((𝓕 (hu.toLp u) : Lp V 2 volume) ξ) = _ from hu',
    smul_smul, mul_neg] at heq
  change (𝓕 N : Lp V 2 volume) ξ = (𝓕 A : X → V) ξ at hn
  rw [hn] at heq
  rw [hb', ← smul_add]
  exact congrArg (fun v => Real.exp (-b * ‖wave ξ‖ ^ 2) • v) heq

end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_euclidean_physical_derivative
#print axioms Mejor.Fourierman.fourierman_euclidean_physical_laplacian
#print axioms Mejor.Fourierman.fourierman_euclidean_pressure_projection
#print axioms Mejor.Fourierman.fourierman_euclidean_solenoidal
#print axioms Mejor.Fourierman.fourierman_euclidean_physical_momentum
