import MMSMPhysical.LocalNative.Deterministic.Spine.Theta
import MMSMPhysical.LocalNative.Deterministic.Spine.MixedKernel

/-! P4, equation (6). Compare the second input under the integral,
then move the output multiplier through the clock factor. -/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

variable {M : Chart d Ω}

private theorem mixed_raw (P : ProductFacts M) (x y : M.X) (z : Ω) :
    (∫ w, productTransport M M.ρ M.ρ x (theta M y) z w ∂M.μ) =
      (∫ w, productTransport M M.ρ M.bessel x y z w ∂M.μ) := by
  apply integral_congr_ae
  filter_upwards [P.translates z _ (unpack_theta M y)] with w hw
  unfold productTransport
  rw [hw]

private theorem mixed_scalar (M : Chart d Ω) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (t : ℝ) (k : Ω) :
    thetaWeight M k * ((-t * fourthRoot ((M.bessel k^2)^3) * decay ν t (M.ρ k^2)) *
      outputWeight d M.bessel k) =
        -amplitude ν t (M.ρ k^2) * outputWeight d M.ρ k := by
  have hb := root_homogeneous hd _ (M.bessel_pos k).le
  have hr := root_homogeneous hd _ (M.nonneg k)
  have hc : thetaWeight M k * Real.sqrt (M.bessel k^(d-1)) =
      Real.sqrt (M.ρ k^(d-1)) :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pow_pos (M.bessel_pos k) (d-1))).ne'
  unfold outputWeight amplitude
  calc
    _ = (-t * decay ν t (M.ρ k^2)) * (thetaWeight M k *
        (fourthRoot ((M.bessel k^2)^3) * (Real.sqrt (M.bessel k^(d-2)) / M.bessel k))) := by ring
    _ = _ := by rw [hb,hc,← hr]; ring

theorem mixed_transfer (P : ProductFacts M) (N : Tensor M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (δ t : ℝ) (ht : 0 ≤ t) (hl : t ≤ δ) (x y : M.X) :
    theta M ((mixedKernel P ν δ).P t x y) = N.P ν t x (theta M y) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [theta_ae M ((mixedKernel P ν δ).P t x y),
    mixed_ae P ν δ t ht hl x y, mixedFlux_ae P x y,
    N.P_ae ν t x (theta M y), tensorCoeff_ae P x (theta M y)] with k hθ hq hc hp hn
  rw [hθ,hq,hc,hp,hn,max_eq_left ht,productCoeff,productCoeff,mixed_raw P]
  simp only [smul_smul]
  exact congrArg (fun c : ℝ => c • productProjection (wave M k)
    (∫ w, productTransport M M.ρ M.bessel x y k w ∂M.μ)) (mixed_scalar M ν hd t k)

end MMSMPhysical.LocalNative.Deterministic
end

