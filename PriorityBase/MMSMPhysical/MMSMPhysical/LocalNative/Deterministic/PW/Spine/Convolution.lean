import MMSMPhysical.LocalNative.Deterministic.PW.Spine.InitialTransform

/-! Transform a physical product by shifting one L² argument of Plancherel.
The two inputs need only be real L² functions with integrable spectra. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

open scoped Real ComplexConjugate
open AttackOnStokes.Bridges.EuclideanSobolev
namespace Pairing
local notation "X" => Euclidean.Space d

theorem inverse_ae (F : Scalar d) (hF : Integrable (F : X → ℂ)) :
    (𝓕⁻ F : Scalar d) =ᵐ[volume] 𝓕⁻ (F : X → ℂ) := by
  have hc : Continuous (𝓕⁻ (F : X → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (show Continuous (fun p : X × X => (-(innerₗ X)) p.1 p.2) from continuous_inner.neg) hF
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ F : Scalar d)).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' := Complex.ofRealCLM.contDiff.comp hg
  have he := inverse_distribution_pairing F hF (hs'.toSchwartzMap hg')
  change (∫ x, (g x : ℂ) * _) = ∫ x, (g x : ℂ) * _ at he
  simpa only [Complex.real_smul, smul_eq_mul] using he

def shift (k : X) (F : Scalar d) : Scalar d :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right volume (-k)) F

theorem shift_ae (k : X) (F : Scalar d) :
    (shift k F : X → ℂ) =ᵐ[volume] (fun s => F (s + -k)) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right volume (-k))

theorem modulation (k : X) (F : Scalar d) (hF : Integrable (F : X → ℂ)) :
    ∀ᵐ x ∂volume, (𝓕⁻ (shift k F) : Scalar d) x =
      Complex.exp (((2 * π * inner ℝ k x : ℝ) : ℂ) * Complex.I) * (𝓕⁻ F : Scalar d) x := by
  have hi : Integrable (shift k F : X → ℂ) :=
    ((measurePreserving_add_right volume (-k)).integrable_comp_of_integrable hF).congr
      (shift_ae k F).symm
  filter_upwards [inverse_ae _ hi,inverse_ae F hF] with x hx he
  rw [hx,he,Real.fourierInv_congr_ae (shift_ae k F) x, Real.fourierInv_eq',
    Real.fourierInv_eq',← integral_const_mul]
  rw [← integral_add_right_eq_self (fun s : X =>
    Complex.exp (((2 * π * inner ℝ s x : ℝ) : ℂ) * Complex.I) • F (s + -k)) k]
  apply integral_congr_ae
  filter_upwards with s
  rw [show s + k + -k = s by abel,inner_add_left,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp only [smul_eq_mul]
  ring

theorem product (v : Euclidean.Field d) (hv : Euclidean.FiniteSlice v)
    (hi : ∀ i, Integrable (fourierField (Angular.input v hv) i : X → ℂ))
    (i j : Fin d) (k : X) :
    𝓕 (fun x : X => ((v x i * v x j : ℝ) : ℂ)) k =
      ∫ s, fourierField (Angular.input v hv) i s *
        fourierField (Angular.input v hv) j (k - s) := by
  let U := Angular.input v hv
  let F := fourierField U
  have hm := modulation k (F j) (hi j)
  have he : (𝓕⁻ (F j) : Scalar d) = U j := fourierInv_fourier_eq (U j)
  rw [he] at hm
  let Z : Scalar d := 𝓕⁻ (shift k (F j))
  calc
    _ = ⟪Z,U i⟫_ℂ := by
      rw [Real.fourier_eq',L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm,(hv i).coeFn_toLp,(hv j).coeFn_toLp] with x hx hxi hxj
      change Z x = Complex.exp (((2 * π * inner ℝ k x : ℝ) : ℂ) * Complex.I) * U j x at hx
      change U i x = (v x i : ℂ) at hxi
      change U j x = (v x j : ℂ) at hxj
      rw [RCLike.inner_apply,hx,hxi,hxj,smul_eq_mul,Complex.ofReal_mul (v x i) (v x j),
        map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
        Complex.conj_I,real_inner_comm k x]
      have he : (((-2 * π * inner ℝ k x : ℝ) : ℂ) * Complex.I) =
          (((2 * π * inner ℝ k x : ℝ) : ℂ) * -Complex.I) := by push_cast; ring
      rw [he]
      ring
    _ = ⟪shift k (F j),F i⟫_ℂ := by
      rw [← Lp.inner_fourier_eq]
      unfold Z
      rw [fourier_fourierInv_eq] <;> rfl
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      have hh := (measurePreserving_add_right volume (-k)).quasiMeasurePreserving.ae
        (Angular.reality v hv j)
      filter_upwards [shift_ae k (F j), hh] with s h hs
      change shift k (F j) s = F j (s + -k) at h
      change conj (F j (-(s + -k))) = F j (s + -k) at hs
      rw [RCLike.inner_apply,h,← hs,starRingEnd_self_apply,
        show -(s + -k) = k - s by abel]
      <;> first | rfl | ring

end Pairing

end MMSMPhysical.LocalNative.Deterministic.PW
end
