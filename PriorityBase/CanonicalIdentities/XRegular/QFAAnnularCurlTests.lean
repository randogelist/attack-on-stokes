import XRegular.QFACompactCurlTests
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Compact solenoidal approximation of real inverse Fourier fields with
smooth annular transverse frequency data in three dimensions. -/
namespace MethbokeAddon.QuasiFeffermanA

open Set Filter MeasureTheory FourierTransform
open scoped Topology ContDiff FourierTransform

namespace CompactCurl

private noncomputable def angular : ℂ := 2 * Real.pi * Complex.I

private theorem angular_ne : angular ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private noncomputable def spectrumValue (g : SchwartzMap Space ℂ) (j : Fin 3) (ξ : Space) : ℂ :=
  (ξ j : ℂ) * g ξ / (angular * (‖ξ‖^2 : ℝ))

private theorem spectrum_smooth (g : SchwartzMap Space ℂ) (j : Fin 3)
    (h0 : g =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ))) :
    ContDiff ℝ ∞ (spectrumValue g j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases hx : ξ = 0
  · subst ξ
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [h0] with x hx
    simp only [spectrumValue, hx, mul_zero, zero_div]
  · have hj : ContDiff ℝ ∞ (fun x : Space => (x j : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j).contDiff
    have hn : ContDiff ℝ ∞ (fun x : Space => ((‖x‖^2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
    have den : angular * ((‖ξ‖^2 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero angular_ne (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    change ContDiffAt ℝ ∞ (fun x : Space => (x j : ℂ) * g x / (angular * (‖x‖^2 : ℝ))) ξ
    simp only [div_eq_mul_inv]
    exact (hj.contDiffAt.mul (g.smooth ⊤).contDiffAt).mul
        (((contDiffAt_const (c := angular)).mul hn.contDiffAt).inv den)

private noncomputable def spectrum (g : SchwartzMap Space ℂ) (j : Fin 3)
    (hc : HasCompactSupport (g : Space → ℂ)) (h0 : g =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ))) :
    SchwartzMap Space ℂ :=
  (hc.mono' (f' := spectrumValue g j) (fun x hx => subset_tsupport _ (fun he => hx (by simp [spectrumValue,he])))).toSchwartzMap
    (spectrum_smooth g j h0)

private noncomputable def complexPotential (g : SchwartzMap Space ℂ) (j : Fin 3)
    (hc : HasCompactSupport (g : Space → ℂ)) (h0 : g =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ))) :
    SchwartzMap Space ℂ := 𝓕⁻ (spectrum g j hc h0)

private theorem inner_coord (ξ : Space) (j : Fin 3) : inner ℝ ξ (coordinateVector j) = ξ j := by
  rw [real_inner_comm]
  simpa only [EuclideanSpace.basisFun_apply,coordinateVector] using EuclideanSpace.basisFun_inner (Fin 3) ℝ ξ j

private theorem fourier_deriv (g : SchwartzMap Space ℂ) (i j : Fin 3)
    (hc : HasCompactSupport (g : Space → ℂ)) (h0 : g =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ))) (ξ : Space) :
    𝓕 (LineDeriv.lineDerivOp (coordinateVector i) (complexPotential g j hc h0)) ξ =
      angular * (ξ i : ℂ) * spectrumValue g j ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq,complexPotential,fourier_fourierInv_eq]
  have hm : (fun x => inner ℝ x (coordinateVector i)).HasTemperateGrowth := ((innerSL ℝ).flip (coordinateVector i)).hasTemperateGrowth
  change angular * (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (coordinateVector i)) (spectrum g j hc h0) ξ) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hm,inner_coord]
  change angular * ((ξ i : ℂ) * spectrumValue g j ξ) = _
  ring

private theorem sqSum (ξ : Space) : ∑ j : Fin 3, (ξ j : ℂ)^2 = ((‖ξ‖^2 : ℝ) : ℂ) := by
  exact_mod_cast (show ∑ j : Fin 3, (ξ j)^2 = ‖ξ‖^2 from by
    simpa only [PiLp.inner_apply,Real.inner_apply,pow_two] using (real_inner_self_eq_norm_sq ξ))

private theorem spectral_sum (g : Fin 3 → SchwartzMap Space ℂ)
    (h0 : ∀ i, g i =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ)))
    (transverse : ∀ ξ, ∑ j : Fin 3, (ξ j : ℂ) * g j ξ = 0) (i : Fin 3) (ξ : Space) :
    (∑ j : Fin 3, (angular * (ξ j : ℂ) * spectrumValue (g i) j ξ -
      angular * (ξ j : ℂ) * spectrumValue (g j) i ξ)) = g i ξ := by
  by_cases hx : ξ = 0
  · subst ξ
    have hz := (h0 i).self_of_nhds
    simpa only [PiLp.zero_apply,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero,Finset.sum_const_zero] using hz.symm
  · have den : ((‖ξ‖^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have entry (j : Fin 3) : angular * (ξ j : ℂ) * spectrumValue (g i) j ξ -
        angular * (ξ j : ℂ) * spectrumValue (g j) i ξ =
        ((ξ j : ℂ)^2 * g i ξ - (ξ i : ℂ)*((ξ j : ℂ)*g j ξ)) / ((‖ξ‖^2 : ℝ) : ℂ) := by
      dsimp only [spectrumValue]
      field_simp [angular_ne, den]
    simp_rw [entry]
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,sqSum,transverse,
      mul_zero,sub_zero]
    field_simp

private theorem complex_reconstruction (g : Fin 3 → SchwartzMap Space ℂ)
    (hc : ∀ i, HasCompactSupport (g i : Space → ℂ))
    (h0 : ∀ i, g i =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ)))
    (transverse : ∀ ξ, ∑ j : Fin 3, (ξ j : ℂ) * g j ξ = 0) (i : Fin 3) :
    (∑ j : Fin 3, (LineDeriv.lineDerivOp (coordinateVector j) (complexPotential (g i) j (hc i) (h0 i)) -
      LineDeriv.lineDerivOp (coordinateVector j) (complexPotential (g j) i (hc j) (h0 j)))) = 𝓕⁻ (g i) := by
  apply (fourierEquiv ℂ (SchwartzMap Space ℂ)).injective
  change 𝓕 (_ : SchwartzMap Space ℂ) = 𝓕 (𝓕⁻ (g i))
  rw [fourier_fourierInv_eq, fourier_sum]
  ext ξ
  have hsub (A B : SchwartzMap Space ℂ) : 𝓕 (A - B) = 𝓕 A - 𝓕 B :=
    (fourierEquiv ℂ (SchwartzMap Space ℂ)).map_sub A B
  simpa only [sum_apply,hsub,sub_apply,fourier_deriv] using
    spectral_sum g h0 transverse i ξ

private theorem real_deriv (p : SchwartzMap Space ℂ) (j : Fin 3) (x : Space) :
    fderiv ℝ (p.postcompCLM Complex.reCLM) x (coordinateVector j) =
      (LineDeriv.lineDerivOp (coordinateVector j) p x).re := by
  change fderiv ℝ (fun y => Complex.reCLM (p y)) x (coordinateVector j) = _
  exact congrArg (fun L : Space →L[ℝ] ℝ => L (coordinateVector j))
    (Complex.reCLM.hasFDerivAt.comp x (p.hasFDerivAt x)).fderiv

/-- A transverse compact frequency field vanishing near zero is exactly
the real inverse Fourier transform of its three coordinates after summing
the curls of the constructed physical Schwartz potentials. -/
theorem annular_inverse_is_curl (g : Fin 3 → SchwartzMap Space ℂ)
    (hc : ∀ i, HasCompactSupport (g i : Space → ℂ))
    (h0 : ∀ i, g i =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ)))
    (transverse : ∀ ξ, ∑ j : Fin 3, (ξ j : ℂ) * g j ξ = 0) :
    ∃ p : Fin 3 → Fin 3 → SchwartzMap Space ℝ, ∀ x : Space, ∀ r : Fin 3,
      (∑ i : Fin 3, ∑ j : Fin 3, mode i j (p i j)) x r = ((𝓕⁻ (g r)) x).re := by
  let P := fun i j => complexPotential (g i) j (hc i) (h0 i)
  let p := fun i j => (P i j).postcompCLM Complex.reCLM
  refine ⟨p,fun x r => ?_⟩
  let b := fun i j k => (LineDeriv.lineDerivOp (coordinateVector k) (P i j) x).re
  have coeff (i j : Fin 3) : mode i j (p i j) x r =
      (if r = i then b i j j else 0) - (if r = j then b i j i else 0) := by
    change (fderiv ℝ (p i j) x (coordinateVector j) • coordinateVector i -
      fderiv ℝ (p i j) x (coordinateVector i) • coordinateVector j) r = _
    simp only [p,real_deriv]
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,coordinateVector,
      PiLp.single_apply, mul_ite, mul_one, mul_zero,b]
  have atx := congrArg (fun F : SchwartzMap Space ℂ => (F x).re)
    (complex_reconstruction g hc h0 transverse r)
  change (∑ i : Fin 3, ∑ j : Fin 3, mode i j (p i j)) x r = _
  simp only [sum_apply,WithLp.ofLp_sum,Finset.sum_apply,coeff,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  simpa only [sum_apply,sub_apply,Complex.re_sum,Complex.sub_re,Finset.sum_sub_distrib,P,b] using atx

/-- Actual compact solenoidal tests converge in the full Schwartz topology
to the real inverse transform of any annular transverse Schwartz spectrum. -/
theorem annular_inverse_test_approximation (g : Fin 3 → SchwartzMap Space ℂ)
    (hc : ∀ i, HasCompactSupport (g i : Space → ℂ))
    (h0 : ∀ i, g i =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ)))
    (transverse : ∀ ξ, ∑ j : Fin 3, (ξ j : ℂ) * g j ξ = 0) :
    ∃ (v : SchwartzMap Space Space) (z : ℕ → SchwartzMap Space Space) (f : ℕ → SpatialMomentumTest),
      (∀ x r, v x r = ((𝓕⁻ (g r)) x).re) ∧ (∀ k, (z k : Space → Space) = (f k).value) ∧
        Tendsto z atTop (𝓝 v) := by
  obtain ⟨p,hp⟩ := annular_inverse_is_curl g hc h0 transverse
  let e := (Fintype.equivFin (Fin 3 × Fin 3)).symm
  obtain ⟨z,f,hzf,hz⟩ := exists_test_approximation (fun a => (e a).1) (fun a => (e a).2)
    (fun a => p (e a).1 (e a).2)
  refine ⟨_,z,f,hp,hzf,?_⟩
  have hsum := e.sum_comp (fun a => mode a.1 a.2 (p a.1 a.2))
  rw [Fintype.sum_prod_type] at hsum
  simpa only [← hsum] using hz

end CompactCurl
end MethbokeAddon.QuasiFeffermanA
