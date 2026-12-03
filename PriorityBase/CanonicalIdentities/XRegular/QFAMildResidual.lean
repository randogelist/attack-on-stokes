import XRegular.QFAMildEvolution

/-! Testing the actual strong time evolution against a solenoidal H¹ field. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory FourierTransform Set MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open scoped FourierTransform Interval

private theorem physical_inner_spectrum (u v : SpatialL2) :
    inner ℝ u v = ∫ ξ, inner ℝ (realVelocityFourier u ξ) (realVelocityFourier v ξ) := by
  let S : SpatialL2 →ₗᵢ[ℝ] ComplexL2 :=
    { toLinearMap := realVelocityFourier.toLinearMap
      norm_map' := fun a => by
        change ‖𝓕 (complexifyL2 a)‖ = ‖a‖
        rw [Lp.norm_fourier_eq, complexifyL2_norm] }
  exact (S.inner_map_map u v).symm.trans (L2.inner_def _ _)

private theorem inner_frequency_gradient (r : ℝ) (u v : ComplexVector) :
    let m := ((2 * Real.pi * Complex.I) * (r : ℂ))
    inner ℝ (m • u) (m • v) = ((2 * Real.pi)^2 * r^2) * inner ℝ u v := by
  intro m
  have hn : ‖m‖^2 = (2 * Real.pi)^2 * r^2 := by
    have e (b : ℝ) : ‖((b : ℂ) * Complex.I) * (r : ℂ)‖^2 = b^2 * r^2 := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one, pow_two]
    simpa only [m, Complex.ofReal_mul, Complex.ofReal_ofNat] using e (2 * Real.pi)
  have h := norm_add_sq_real (m • u) (m • v)
  rw [← smul_add, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, hn,
    norm_add_sq_real u v] at h
  nlinarith only [h]

private theorem gradient_inner_spectrum {ν : ℝ} (u z : PhysicalH1Sigma) :
    (fun ξ => ν * ∑ j : Fin 3, inner ℝ (realVelocityFourier (u.val j.succ) ξ)
      (realVelocityFourier (z.val j.succ) ξ)) =ᵐ[volume] fun ξ =>
        heatDampingRate ν ξ * inner ℝ (realVelocityFourier (u.val 0) ξ) (realVelocityFourier (z.val 0) ξ) := by
  filter_upwards [H1Fourier.spatialWeakGradient_fourier_ae (physicalH1Sigma_weakGradient u),
    H1Fourier.spatialWeakGradient_fourier_ae (physicalH1Sigma_weakGradient z)] with ξ hu hz
  let h := inner ℝ (realVelocityFourier (u.val 0) ξ) (realVelocityFourier (z.val 0) ξ)
  have he j : inner ℝ (realVelocityFourier (u.val (Fin.succ j)) ξ) (realVelocityFourier (z.val j.succ) ξ) =
      (2 * Real.pi)^2 * ((ξ j)^2 * h) := by
    change inner ℝ ((𝓕 (complexifyL2 _) : ComplexL2) ξ) ((𝓕 (complexifyL2 _) : ComplexL2) ξ) = _
    rw [hu j, hz j, inner_frequency_gradient]
    have hj : inner ℝ ξ (coordinateVector j) = ξ j := by
      simpa only [coordinateVector, EuclideanSpace.basisFun_apply] using EuclideanSpace.inner_basisFun_real (Fin 3) ξ j
    rw [hj,mul_assoc]
    rfl
  simp only [he, ← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
  dsimp only [h, heatDampingRate]
  ring

/-- Spatial integration by parts for an L² Laplacian given by the actual
whole-space H¹ graph's Fourier transform. -/
theorem h1_laplacian_pairing {ν : ℝ} (u z : PhysicalH1Sigma) (b : SpatialL2)
    (hb : ⇑(realVelocityFourier b) =ᵐ[volume] fun ξ =>
      -(heatDampingRate ν ξ • (realVelocityFourier (u.val 0) ξ))) :
    inner ℝ b (z.val 0) + ν * ∑ j : Fin 3, inner ℝ (u.val j.succ) (z.val j.succ) = 0 := by
  rw [physical_inner_spectrum b]
  simp_rw [physical_inner_spectrum (u.val (Fin.succ _)) (z.val (Fin.succ _))]
  have hi j := L2.integrable_inner (𝕜 := ℝ) (realVelocityFourier (u.val (Fin.succ j)))
    (realVelocityFourier (z.val j.succ))
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j), ← integral_const_mul,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) (realVelocityFourier b) (realVelocityFourier (z.val 0)))
      ((integrable_finsetSum Finset.univ (fun j _ => hi j)).const_mul ν)]
  apply integral_eq_zero_of_ae
  filter_upwards [hb,gradient_inner_spectrum (ν := ν) u z] with ξ h₁ h₂
  change inner ℝ (realVelocityFourier b ξ) (realVelocityFourier (z.val 0) ξ) + _ = 0
  rw [h₂,h₁, inner_neg_left,real_inner_smul_left,neg_add_cancel]

/-- At almost every time the original mild acceleration, physical convection
and viscous weak-gradient work cancel simultaneously against every H¹
solenoidal test field, including tests depending on the competing path. -/
theorem h1_mild_window_residual {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) :
    ∃ q : ℝ → SpatialL2, MemLp q 2 (volume.restrict (Ioc 0 w.duration)) ∧
      (∀ t ∈ Icc (0 : ℝ) w.duration, w.velocity t = d.val 0 + ∫ s in (0 : ℝ)..t, q s) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 w.duration), HasDerivAt w.velocity (q t) t ∧
        ∀ z : PhysicalH1Sigma,
          inner ℝ (q t) (z.val 0) + inner ℝ (restartConvection w.path w.path t) (z.val 0) +
            ν * ∑ j : Fin 3, inner ℝ
              ((w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t)).val j.succ) (z.val j.succ) = 0 := by
  obtain ⟨_,q,hq,eqn,h⟩ := h1_mild_window_strong_evolution w
  refine ⟨q,hq,eqn,?_⟩
  filter_upwards [h] with t ht
  refine ⟨ht.1,fun z => ?_⟩
  let c := restartConvection w.path w.path t
  let P := LerayMultiplier.realLeray c
  let u := w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t)
  have hb : ⇑(realVelocityFourier (q t + P)) =ᵐ[volume] fun ξ => -(heatDampingRate ν ξ • realVelocityFourier (u.val 0) ξ) := by
    rw [map_add]
    filter_upwards [ht.2, Lp.coeFn_add (realVelocityFourier (q t)) (realVelocityFourier P)] with ξ hq' hsum
    rw [hsum,Pi.add_apply,hq']
    exact sub_add_cancel _ _
  have hid := h1_laplacian_pairing u z (q t + P) hb
  rw [inner_add_left, show inner ℝ P (z.val 0) = inner ℝ c (z.val 0) from
    (LerayMultiplier.inner_realLeray_left _ _).trans (congrArg (inner ℝ c)
      ((LeraySolenoidal.realLeray_eq_self_iff_solenoidal _).mpr (physicalH1Sigma_solenoidal z)))] at hid
  exact hid

end AttackOnStokes.QFAEquivalence3
