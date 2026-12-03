import PriorityIdentities.FouriermanEuclideanFlux
import XRegular.QFAEnstrophyControl
import PriorityIdentities.FouriermanWholeSpace
import MethbokeAddon.QuasiFeffermanA.FourierMultipliers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Sharp Fourier moment interpolation, three-dimensional Agmon control, and native convection. -/
namespace AttackOnStokes.QFAEquivalence3
open Set MeasureTheory Real
local notation "Frequency" => EuclideanSpace ℝ (Fin 3)

/-- The three-dimensional resolvent kernel governing the sharp Fourier interpolation. -/
theorem integral_agmon_kernel {R : ℝ} (hR : 0 < R) :
    (∫ k : Frequency, (‖k‖ ^ 2 * (R ^ 2 + ‖k‖ ^ 2))⁻¹) = 2 * π ^ 2 / R := by
  let f := fun y : ℝ => (y ^ 2 * (R ^ 2 + y ^ 2))⁻¹
  change (∫ k : Frequency, f ‖k‖) = _
  rw [integral_fun_norm_addHaar volume f]
  have radial : (∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ Frequency - 1) • f y) =
      (R ^ 2)⁻¹ * (∫ y in Ioi (0 : ℝ), (1 + (R⁻¹ * y) ^ 2)⁻¹) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y (hy : 0 < y)
    simp [f, smul_eq_mul]
    field_simp [hR.ne', hy.ne']
  rw [radial, integral_comp_mul_left_Ioi (fun z : ℝ => (1 + z ^ 2)⁻¹) 0 (inv_pos.mpr hR)]
  have ball : (volume : Measure Frequency).real (Metric.ball 0 1) = π * 4 / 3 := by
    simp [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  simp [ball, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

/-- The first and second Fourier moments in three dimensions control the full
frequency integral, with the exact resolvent constant. -/
theorem fourier_L1_of_two_moments {F : Type*} [NormedAddCommGroup F] {f : Frequency → F}
    (hm : AEStronglyMeasurable f volume)
    (h₁ : Integrable (fun k => ‖k‖ ^ 2 * ‖f k‖ ^ 2) volume)
    (h₂ : Integrable (fun k => ‖k‖ ^ 4 * ‖f k‖ ^ 2) volume) :
    Integrable f volume ∧
    (∫ k, ‖f k‖) ^ 2 ≤ 4 * π ^ 2 * sqrt ((∫ k, ‖k‖ ^ 2 * ‖f k‖ ^ 2) *
      (∫ k, ‖k‖ ^ 4 * ‖f k‖ ^ 2)) := by
  let A := ∫ k, ‖k‖ ^ 2 * ‖f k‖ ^ 2
  let B := ∫ k, ‖k‖ ^ 4 * ‖f k‖ ^ 2
  let J := ∫ k, ‖f k‖
  have ha : 0 ≤ A := integral_nonneg (fun _ => by positivity)
  have hb : 0 ≤ B := integral_nonneg (fun _ => by positivity)
  have hpol (R : ℝ) (hR : 0 < R) : Integrable f volume ∧
      J ^ 2 ≤ (2 * π ^ 2 / R) * (R ^ 2 * A + B) := by
    let P (k : Frequency) := ‖k‖ ^ 2 * (R ^ 2 + ‖k‖ ^ 2)
    let W (k : Frequency) := (P k)⁻¹
    let Q (k : Frequency) := R ^ 2 * (‖k‖ ^ 2 * ‖f k‖ ^ 2) + ‖k‖ ^ 4 * ‖f k‖ ^ 2
    have hwi : (∫ k, W k) = 2 * π ^ 2 / R := integral_agmon_kernel hR
    have hw : Integrable W volume := by
      by_contra hn
      rw [integral_undef hn] at hwi
      exact (ne_of_lt (by positivity : 0 < 2 * π ^ 2 / R)) hwi
    have hq : Integrable Q volume := (h₁.const_mul _).add h₂
    have hqi : (∫ k, Q k) = R ^ 2 * A + B := by
      change (∫ k, R ^ 2 * (‖k‖ ^ 2 * ‖f k‖ ^ 2) + ‖k‖ ^ 4 * ‖f k‖ ^ 2) = _
      rw [integral_add (h₁.const_mul _) h₂, integral_const_mul]
    have hyoung (c : ℝ) : ∀ᵐ k ∂volume, 2 * c * ‖f k‖ ≤ W k + c ^ 2 * Q k := by
      have hz : ∀ᵐ k : Frequency ∂volume, k ≠ 0 := by simp [ae_iff]
      filter_upwards [hz] with k hk
      have hp : 0 < P k := by dsimp [P]; positivity [norm_pos_iff.mpr hk]
      have he : Q k = ‖f k‖ ^ 2 * P k := by dsimp [Q, P]; ring
      rw [he]
      change _ ≤ (P k)⁻¹ + _
      field_simp [hp]
      nlinarith only [sq_nonneg (c * ‖f k‖ * P k - 1)]
    have hi : Integrable f volume := by
      apply (hw.add hq).mono' hm
      filter_upwards [hyoung 1] with k hk
      change ‖f k‖ ≤ W k + Q k
      linarith [norm_nonneg (f k)]
    refine ⟨hi, ?_⟩
    have hquad (c : ℝ) : 0 ≤ (R ^ 2 * A + B) * (c * c) + (-2 * J) * c + 2 * π ^ 2 / R := by
      have h := integral_mono_ae (hi.norm.const_mul (2 * c)) (hw.add (hq.const_mul (c ^ 2))) (hyoung c)
      change (∫ k, 2 * c * ‖f k‖) ≤ ∫ k, W k + c ^ 2 * Q k at h
      rw [integral_const_mul, integral_add hw (hq.const_mul _), integral_const_mul, hwi, hqi] at h
      change 2 * c * J ≤ _ at h
      linarith only [h]
    have hd := discrim_le_zero hquad
    unfold discrim at hd
    nlinarith only [hd]
  refine ⟨(hpol 1 one_pos).1, ?_⟩
  have hh (R : ℝ) : 0 ≤ (2 * π ^ 2 * A) * (R * R) + (-J ^ 2) * R + 2 * π ^ 2 * B := by
    by_cases hR : 0 < R
    · have h := (hpol R hR).2
      field_simp [hR] at h
      linarith only [h]
    · have hr : 0 ≤ -R := by linarith only [hR]
      nlinarith only [mul_nonneg (sq_nonneg J) hr,
        mul_nonneg (show 0 ≤ 2 * π ^ 2 * A by positivity) (sq_nonneg R),
        show 0 ≤ 2 * π ^ 2 * B by positivity]
  have hd := discrim_le_zero hh
  unfold discrim at hd
  change J ^ 2 ≤ 4 * π ^ 2 * sqrt (A * B)
  apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
  nlinarith only [hd]

open FourierTransform QFA.Endpoints.Agmon
open scoped FourierTransform BoundedContinuousFunction BigOperators

/-- A Plancherel velocity with two finite spectral moments has a bounded
continuous representative. The constant uses the native 2π convention. -/
theorem agmon_of_spectral_moments (v : ComplexL2) {D E : ℝ}
    (h₁ : Integrable (fun k : Frequency => (2 * π) ^ 2 * ‖k‖ ^ 2 * ‖(𝓕 v : ComplexL2) k‖ ^ 2))
    (h₂ : Integrable (fun k : Frequency => (2 * π) ^ 4 * ‖k‖ ^ 4 * ‖(𝓕 v : ComplexL2) k‖ ^ 2))
    (hD : D = ∫ k, (2 * π) ^ 2 * ‖k‖ ^ 2 * ‖(𝓕 v : ComplexL2) k‖ ^ 2)
    (hE : E = ∫ k, (2 * π) ^ 4 * ‖k‖ ^ 4 * ‖(𝓕 v : ComplexL2) k‖ ^ 2) :
    ∃ V : Frequency →ᵇ ComplexVector, (V : Frequency → ComplexVector) =ᵐ[volume] v ∧
      ‖V‖ ^ 2 ≤ sqrt (D * E) / (2 * π) := by
  let f : Frequency → ComplexVector := (𝓕 v : ComplexL2)
  have hc : 0 < 2 * π := by positivity
  have int₁ := h₁.const_mul ((2 * π) ^ 2)⁻¹
  have int₂ := h₂.const_mul ((2 * π) ^ 4)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul] at int₁ int₂
  let A := ∫ k, ‖k‖ ^ 2 * ‖f k‖ ^ 2
  let B := ∫ k, ‖k‖ ^ 4 * ‖f k‖ ^ 2
  have ha : 0 ≤ A := integral_nonneg (fun _ => by positivity)
  have hb : 0 ≤ B := integral_nonneg (fun _ => by positivity)
  have hd : D = (2 * π) ^ 2 * A := by simpa only [mul_assoc, integral_const_mul, A, f] using hD
  have he : E = (2 * π) ^ 4 * B := by simpa only [mul_assoc, integral_const_mul, B, f] using hE
  obtain ⟨hf, bound⟩ := fourier_L1_of_two_moments (f := f) (Lp.aestronglyMeasurable _) int₁ int₂
  have hf₁ := memLp_one_iff_integrable.mpr hf
  let V := Real.Lp.fourierTransformInv (hf₁.toLp f)
  have hv : (V : Frequency → ComplexVector) = 𝓕⁻ f := Real.Lp.fourierTransformInv_toLp _
  refine ⟨V, by rw [hv]; exact Mejor.Fourierman.fourierman_euclidean_inverse_ae v hf, ?_⟩
  have hnorm : ‖V‖ ≤ ∫ k, ‖f k‖ := by
    apply (BoundedContinuousFunction.norm_le (integral_nonneg (fun _ => norm_nonneg _))).mpr
    intro x
    change ‖(V : Frequency → ComplexVector) x‖ ≤ _
    rw [hv, Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Circle.norm_smul])
  have hj : 0 ≤ ∫ k, ‖f k‖ := integral_nonneg (fun _ => norm_nonneg _)
  apply ((sq_le_sq₀ (norm_nonneg _) hj).mpr hnorm).trans
  change _ ≤ sqrt (D * E) / (2 * π)
  apply bound.trans
  rw [hd, he, le_div_iff₀ hc]
  apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [mul_pow, mul_pow, sq_sqrt (mul_nonneg ha hb), sq_sqrt (by positivity)]
  ring_nf
  exact le_rfl

open MethbokeAddon.QuasiFeffermanA.FourierMultipliers QFA.LC001SpectralReduction

/-- Schwartz derivative witnesses realize both normalized Fourier moments on ℝ³. -/
theorem wholeSpaceSpectralEndpoint : WholeSpaceSpectralEndpoint := by
  intro v G L h
  apply nativeSpectralRealization_of_fourierNormAE
  constructor
  · filter_upwards [ae_all_iff.mpr (fun j => gradient_fourier_ae h j)] with k hk
    change (∑ j, ‖(𝓕 (G j) : ComplexL2) k‖ ^ 2) =
      (2 * π) ^ 2 * ‖k‖ ^ 2 * ‖(𝓕 v : ComplexL2) k‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq k, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hk j, EuclideanSpace.inner_basisFun_real, norm_smul]
    simp [mul_pow, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, sq_abs]
  · filter_upwards [laplacian_fourier_ae h] with k hk
    change ‖(𝓕 L : ComplexL2) k‖ ^ 2 = (2 * π) ^ 4 * ‖k‖ ^ 4 * ‖(𝓕 v : ComplexL2) k‖ ^ 2
    rw [hk, norm_smul]
    simp [norm_pow, mul_pow, Real.norm_of_nonneg pi_pos.le]
    ring_nf
    simp

/-- The native vector-valued whole-space Agmon endpoint, including the bounded
continuous representative and the full-volume constant. -/
theorem wholeSpaceAgmonEndpoint : WholeSpaceAgmonEndpoint := by
  intro v G L h
  have s := wholeSpaceSpectralEndpoint v G L h
  exact agmon_of_spectral_moments v s.gradient_integrable s.laplacian_integrable
    s.gradient_identity s.laplacian_identity

open MethbokeAddon.QuasiFeffermanA H1Spectral QFA.Endpoints.Representation
open Mejor.Fourierman

/-- Sharp Agmon control for the actual real L² velocity and its native weak
first and second derivatives. -/
theorem physical_agmon_ae (u : SpatialL2) (G : Fin 3 → SpatialL2) (H : Fin 3 → Fin 3 → SpatialL2)
    (hu : SpatialWeakGradient u G) (hg : ∀ i, SpatialWeakGradient (G i) (H i)) :
    ∀ᵐ x ∂volume, ‖u x‖ ^ 2 ≤ sqrt ((∑ i, ‖G i‖ ^ 2) * ‖∑ i, H i i‖ ^ 2) / (2 * π) := by
  let F (z : SpatialL2) := (𝓕 (complexifyL2 z) : ComplexL2)
  let d (i : Fin 3) (k : Frequency) := (2 * π) ^ 2 * ‖k‖ ^ 2 * ‖F (G i) k‖ ^ 2
  have hd (i : Fin 3) : Integrable (d i) volume := integrable_fourier_gradient (hg i)
  have he : (fun k : Frequency => ∑ i, d i k) =ᵐ[volume]
      (fun k => (2 * π) ^ 4 * ‖k‖ ^ 4 * ‖F u k‖ ^ 2) := by
    filter_upwards [spatialWeakGradient_fourier_norm_ae hu] with k hk
    change (∑ i, (2 * π) ^ 2 * ‖k‖ ^ 2 * ‖F (G i) k‖ ^ 2) = _
    rw [← Finset.mul_sum]
    change (∑ i, ‖F (G i) k‖ ^ 2) = (2 * π) ^ 2 * ‖k‖ ^ 2 * ‖F u k‖ ^ 2 at hk
    rw [hk]
    ring
  have hint := (integrable_finsetSum Finset.univ (fun i _ => hd i)).congr he
  have hnorm : (∫ k, (2 * π) ^ 4 * ‖k‖ ^ 4 * ‖F u k‖ ^ 2) = ‖∑ i, H i i‖ ^ 2 := by
    rw [← integral_congr_ae he, integral_finsetSum _ (fun i _ => hd i)]
    apply Eq.trans _ (wholeSpaceThree_laplacian_norm_sq_eq_hessian u G H hu hg)
    exact Finset.sum_congr rfl fun i _ => integral_fourier_gradient (hg i)
  obtain ⟨V, hV, hbound⟩ := agmon_of_spectral_moments (complexifyL2 u)
    (integrable_fourier_gradient hu) hint (integral_fourier_gradient hu).symm hnorm.symm
  filter_upwards [hV, complexifyL2_ae u] with x hx hreal
  have hn : ‖V x‖ = ‖u x‖ := by rw [hx, hreal, LinearIsometry.norm_map]
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((hn ▸ V.norm_coe_le_norm x))).trans hbound

private theorem integral_realL2_norm_sq (z : SpatialL2) :
    (∫ x, ‖z x‖ ^ 2) = ‖z‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) z z).symm

private theorem physical_convection_sq_of_pointwise {u : SpatialL2} {G : Fin 3 → SpatialL2}
    {C : ℝ} (hb : ∀ᵐ x ∂volume, ‖u x‖ ^ 2 ≤ C) {n : SpatialL2}
    (hn : ∀ᵐ x ∂volume, n x = ∑ i, inner ℝ (u x) (coordinateVector i) • G i x) :
    ‖n‖ ^ 2 ≤ C * ∑ i, ‖G i‖ ^ 2 := by
  have hpoint : ∀ᵐ x ∂volume, ‖n x‖ ^ 2 ≤ C * ∑ i, ‖G i x‖ ^ 2 := by
    filter_upwards [hb, hn] with x hx hnx
    have hc (j : Fin 3) : inner ℝ (u x) (coordinateVector j) = u x j := by
      simpa only [coordinateVector, EuclideanSpace.basisFun_apply] using
        EuclideanSpace.inner_basisFun_real (Fin 3) (u x) j
    rw [hnx]
    simp_rw [hc]
    have ht := norm_sum_le (s := Finset.univ) (fun j : Fin 3 => (u x j) • G j x)
    simp only [norm_smul] at ht
    calc
      _ ≤ (∑ j, ‖u x j‖ * ‖G j x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)).mpr ht
      _ ≤ (∑ j, ‖u x j‖ ^ 2) * ∑ j, ‖G j x‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by
        rw [← EuclideanSpace.norm_sq_eq]
        exact mul_le_mul_of_nonneg_right hx (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hInt (z : SpatialL2) : Integrable (fun x => ‖z x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  have hi := integral_mono_ae (hInt n)
    ((integrable_finsetSum Finset.univ (fun j _ => hInt (G j))).const_mul C) hpoint
  rw [integral_realL2_norm_sq n, integral_const_mul, integral_finsetSum _ (fun j _ => hInt (G j))] at hi
  simpa only [integral_realL2_norm_sq] using hi

/-- The actual directional convection has no component-count loss in its
L² bound. The columns of the weak gradient are summed in squared norm. -/
theorem physical_convection_sq_le_agmon {u : SpatialL2} {G : Fin 3 → SpatialL2}
    {H : Fin 3 → Fin 3 → SpatialL2} (hu : SpatialWeakGradient u G)
    (hg : ∀ i, SpatialWeakGradient (G i) (H i)) {n : SpatialL2}
    (hn : ∀ᵐ x ∂volume, n x = ∑ i, inner ℝ (u x) (coordinateVector i) • G i x) :
    ‖n‖ ^ 2 ≤ (sqrt ((∑ i, ‖G i‖ ^ 2) * ‖∑ i, H i i‖ ^ 2) / (2 * π)) *
      ∑ i, ‖G i‖ ^ 2 := physical_convection_sq_of_pointwise (physical_agmon_ae u G H hu hg) hn

private theorem cubic_of_agmon_bound {ν D B N W : ℝ} (hν : 0 < ν)
    (hd : 0 ≤ D) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hcn : N ^ 2 ≤ sqrt (D * B ^ 2) / (2 * π) * D) (hwork : W ≤ B * N) :
    2 * W - 2 * ν * B ^ 2 ≤ 27 / (512 * π ^ 2 * ν ^ 3) * D ^ 3 := by
  let x := sqrt (sqrt D)
  let y := sqrt B
  let A := sqrt (1 / (2 * π))
  have hx : 0 ≤ x := sqrt_nonneg _
  have hy : 0 ≤ y := sqrt_nonneg _
  have ha : 0 ≤ A := sqrt_nonneg _
  have hx₂ : x ^ 2 = sqrt D := sq_sqrt (sqrt_nonneg _)
  have hx₄ : x ^ 4 = D := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hx₂, sq_sqrt hd]
  have hy₂ : y ^ 2 = B := sq_sqrt hB
  have ha₂ : A ^ 2 = 1 / (2 * π) := sq_sqrt (by positivity)
  have hroot : sqrt (D * B ^ 2) = x ^ 2 * y ^ 2 := by rw [sqrt_mul hd, sqrt_sq hB, hx₂, hy₂]
  have hn' : N ≤ A * x ^ 3 * y := by
    apply (sq_le_sq₀ hN (mul_nonneg (mul_nonneg ha (pow_nonneg hx _)) hy)).mp
    rw [hroot, ← hx₄] at hcn
    calc
      _ ≤ (x ^ 2 * y ^ 2) / (2 * π) * x ^ 4 := hcn
      _ = _ := by rw [mul_pow, mul_pow, ha₂]; ring
  have hp : W ≤ A * x ^ 3 * y ^ 3 := by
    calc
      _ ≤ B * N := hwork
      _ ≤ B * (A * x ^ 3 * y) := mul_le_mul_of_nonneg_left hn' hB
      _ = _ := by rw [← hy₂]; ring
  have hab := optimized_cubic_absorption hx hy ha hν
  have hL : B ^ 2 = y ^ 4 := by rw [← hy₂]; ring
  have hA : A ^ 4 = (1 / (2 * π)) ^ 2 := by rw [← ha₂]; ring
  rw [hA, hx₄] at hab
  change 2 * W - 2 * ν * B ^ 2 ≤ _
  rw [hL]
  calc
    _ ≤ 2 * A * x ^ 3 * y ^ 3 - 2 * ν * y ^ 4 := by linarith only [hp]
    _ ≤ 27 * (1 / (2 * π)) ^ 2 / (128 * ν ^ 3) * D ^ 3 := hab
    _ = _ := by field_simp; ring

/-- The native convection and viscous terms obey an explicit cubic bound,
uniform over real whole-space slices with an L² weak Hessian. -/
theorem physical_convection_cubic {ν : ℝ} (hν : 0 < ν)
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hu : SpatialWeakGradient u G) (hg : ∀ i, SpatialWeakGradient (G i) (H i))
    {n : SpatialL2} (hn : ∀ᵐ x ∂volume,
      n x = ∑ i, inner ℝ (u x) (coordinateVector i) • G i x) :
    2 * inner ℝ (∑ i, H i i) n - 2 * ν * ‖∑ i, H i i‖ ^ 2 ≤
      27 / (512 * π ^ 2 * ν ^ 3) * (∑ i, ‖G i‖ ^ 2) ^ 3 := by
  exact cubic_of_agmon_bound hν (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (physical_convection_sq_le_agmon hu hg hn) (real_inner_le_norm _ _)

/-- At the coefficient used by the registered restart budget, the physical
cubic bound follows solely from the spatial weak derivatives and convection. -/
theorem calibrated_physical_convection_cubic {ν : ℝ} (hν : 0 < ν)
    {u : SpatialL2} {G : Fin 3 → SpatialL2} {H : Fin 3 → Fin 3 → SpatialL2}
    (hu : SpatialWeakGradient u G) (hg : ∀ i, SpatialWeakGradient (G i) (H i))
    {n : SpatialL2} (hn : ∀ᵐ x ∂volume,
      n x = ∑ i, inner ℝ (u x) (coordinateVector i) • G i x) :
    2 * inner ℝ (∑ i, H i i) n - 2 * ν * ‖∑ i, H i i‖ ^ 2 ≤
      27 / (32 * π ^ 4 * ν ^ 3) * (∑ i, ‖G i‖ ^ 2) ^ 3 := by
  apply (physical_convection_cubic hν hu hg hn).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hπ : π ^ 2 ≤ 16 := by nlinarith only [Real.pi_lt_four, Real.pi_pos, mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (add_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 4))]
  nlinarith only [mul_nonneg (show 0 ≤ π ^ 2 * ν ^ 3 by positivity) (sub_nonneg.mpr hπ)]

open MethbokeAddon.QuasiFeffermanA.LerayMultiplier

/-- Single-time work bound for the spectral enstrophy identity of the nonlinear
mild solution. The fourth Fourier moment is sufficient; no physical Hessian or
time derivative is required. -/
theorem spectral_convection_cubic {ν : ℝ} (hν : 0 < ν)
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hu : SpatialWeakGradient u G)
    {n : SpatialL2} (hn : ∀ᵐ x ∂volume,
      n x = ∑ i, inner ℝ (u x) (coordinateVector i) • G i x)
    {U F : Frequency → ComplexVector} (hU : U =ᵐ[volume] (𝓕 (complexifyL2 u) : ComplexL2))
    (hF : F =ᵐ[volume] (𝓕 (complexifyL2 (realLeray n)) : ComplexL2))
    (hI : Integrable (fun k : Frequency => ((2 * π) ^ 2 * ‖k‖ ^ 2) ^ 2 * ‖U k‖ ^ 2)) :
    let p (k : Frequency) := (2 * π) ^ 2 * ‖k‖ ^ 2;
    -(2 * ∫ k, p k * inner ℝ (F k) (U k)) - 2 * ν * (∫ k, (p k)^2 * ‖U k‖^2) ≤
      27 / (512 * π ^ 2 * ν ^ 3) * (∑ i, ‖G i‖ ^ 2) ^ 3 := by
  let p (k : Frequency) := (2 * π) ^ 2 * ‖k‖ ^ 2
  let Z (k : Frequency) := p k • U k
  let E := ∫ k, (p k)^2 * ‖U k‖^2
  let D := ∑ i, ‖G i‖ ^ 2
  let NF := (𝓕 (complexifyL2 (realLeray n)) : ComplexL2)
  have he : 0 ≤ E := integral_nonneg (fun _ => by positivity)
  have hp (k) : 0 ≤ p k := by dsimp [p]; positivity
  have hnorm (k) : ‖Z k‖ ^ 2 = (p k)^2 * ‖U k‖^2 := by simp [Z, norm_smul, mul_pow, Real.norm_of_nonneg (hp k)]
  have hm : AEStronglyMeasurable U volume := (Lp.aestronglyMeasurable _).congr hU.symm
  have hZ : MemLp Z 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm ((show Measurable p by dsimp [p]; fun_prop).aestronglyMeasurable.smul hm)).mpr
    change Integrable (fun k => ‖Z k‖ ^ 2) volume
    exact hI.congr (Filter.Eventually.of_forall fun k => (hnorm k).symm)
  let z : ComplexL2 := hZ.toLp Z
  have hze : ‖z‖ ^ 2 = E := by
    rw [← integral_norm_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [hZ.coeFn_toLp] with k hk
    exact (congrArg (fun q : ComplexVector => ‖q‖ ^ 2) hk).trans (hnorm k)
  have hI' : (fun k : Frequency => (p k)^2 * ‖U k‖^2) =ᵐ[volume]
      (fun k => (2 * π) ^ 4 * ‖k‖ ^ 4 * ‖(𝓕 (complexifyL2 u) : ComplexL2) k‖ ^ 2) := by
    filter_upwards [hU] with k hk
    simp only [p, hk, mul_pow]; ring
  obtain ⟨V, hV, hbound⟩ := agmon_of_spectral_moments (complexifyL2 u)
    (integrable_fourier_gradient hu) (hI.congr hI') (integral_fourier_gradient hu).symm
    (integral_congr_ae hI')
  have hvel : ∀ᵐ x ∂volume, ‖u x‖ ^ 2 ≤ sqrt (D * E) / (2 * π) := by
    filter_upwards [hV, complexifyL2_ae u] with x hx hreal
    have hh : ‖V x‖ = ‖u x‖ := by rw [hx, hreal, LinearIsometry.norm_map]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((hh ▸ V.norm_coe_le_norm x))).trans hbound
  have hpair : (∫ k, p k * inner ℝ (F k) (U k)) = inner ℝ NF z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hZ.coeFn_toLp, hF] with k hk hf
    change p k * inner ℝ (F k) (U k) = inner ℝ (NF k) (z k)
    rw [show z k = p k • U k from hk, real_inner_smul_right, hf]
  have hnf : ‖NF‖ ≤ ‖n‖ := by simpa [NF, Lp.norm_fourier_eq, complexifyL2_norm] using norm_realLeray_le n
  have hwork : -inner ℝ NF z ≤ ‖z‖ * ‖n‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm NF z).trans (by simpa only [mul_comm ‖z‖] using mul_le_mul_of_nonneg_right hnf (norm_nonneg z)))
  have hb := cubic_of_agmon_bound hν (show 0 ≤ D from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (norm_nonneg z) (norm_nonneg n) (by rw [hze]; exact physical_convection_sq_of_pointwise hvel hn) hwork
  rw [hze] at hb
  change -(2 * ∫ k, p k * inner ℝ (F k) (U k)) - 2 * ν * E ≤ _
  rw [hpair]
  simpa only [mul_neg] using hb

/-- The dissipative and nonlinear frequency integrals in the actual mild
enstrophy balance, in the heat-damping normalization `4π²ν|ξ|²`. -/
theorem calibrated_spectral_convection {ν : ℝ} (hν : 0 < ν)
    {u : SpatialL2} {G : Fin 3 → SpatialL2} (hu : SpatialWeakGradient u G)
    {n : SpatialL2} (hn : ∀ᵐ x ∂volume,
      n x = ∑ i, inner ℝ (u x) (coordinateVector i) • G i x)
    {U F : Frequency → ComplexVector} (hU : U =ᵐ[volume] (𝓕 (complexifyL2 u) : ComplexL2))
    (hF : F =ᵐ[volume] (𝓕 (complexifyL2 (realLeray n)) : ComplexL2))
    (hI : Integrable (fun k : Frequency => (4 * π ^ 2 * ν * ‖k‖ ^ 2) ^ 2 * ‖U k‖ ^ 2)) :
    let k (ξ : Frequency) := 4 * π ^ 2 * ν * ‖ξ‖ ^ 2;
    -(2 * ∫ ξ, k ξ * inner ℝ (F ξ) (U ξ)) - 2 * (∫ ξ, (k ξ)^2 * ‖U ξ‖^2) ≤
      ν * (27 / (32 * π ^ 4 * ν ^ 3) * (∑ i, ‖G i‖ ^ 2) ^ 3) := by
  let p (ξ : Frequency) := (2 * π) ^ 2 * ‖ξ‖ ^ 2
  let k (ξ : Frequency) := 4 * π ^ 2 * ν * ‖ξ‖ ^ 2
  have hk (ξ) : k ξ = ν * p ξ := by dsimp [k, p]; ring
  have hi : Integrable (fun ξ => (p ξ)^2 * ‖U ξ‖^2) volume := by
    refine (hI.const_mul (ν ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun ξ => ?_)
    change (ν ^ 2)⁻¹ * ((k ξ)^2 * ‖U ξ‖^2) = _
    rw [hk, mul_pow]
    field_simp
  have h := spectral_convection_cubic hν hu hn hU hF hi
  let D := ∑ i, ‖G i‖ ^ 2
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hπ : π ^ 2 ≤ 16 := by nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (add_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 4))]
  have hC : 27 / (512 * π ^ 2 * ν ^ 3) ≤ 27 / (32 * π ^ 4 * ν ^ 3) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [mul_nonneg (show 0 ≤ π ^ 2 * ν ^ 3 by positivity) (sub_nonneg.mpr hπ)]
  have he (ξ) : (k ξ)^2 * ‖U ξ‖^2 = ν ^ 2 * ((p ξ)^2 * ‖U ξ‖^2) := by rw [hk]; ring
  have hw (ξ) : k ξ * inner ℝ (F ξ) (U ξ) = ν * (p ξ * inner ℝ (F ξ) (U ξ)) := by rw [hk, mul_assoc]
  change -(2 * ∫ ξ, k ξ * inner ℝ (F ξ) (U ξ)) - 2 * (∫ ξ, (k ξ)^2 * ‖U ξ‖^2) ≤ _
  simp_rw [he, hw, integral_const_mul]
  change -(2 * ∫ ξ, p ξ * inner ℝ (F ξ) (U ξ)) - 2 * ν * (∫ ξ, (p ξ)^2 * ‖U ξ‖^2) ≤
    27 / (512 * π ^ 2 * ν ^ 3) * D ^ 3 at h
  have hb := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hd _))) hν.le
  linarith only [hb]

end AttackOnStokes.QFAEquivalence3
