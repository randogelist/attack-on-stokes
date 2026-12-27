import MMSMPhysical.LocalNative.Deterministic.Spine.Products

/-!
P1 and P4. Change only the first input of the graph product.
The multiplier at a zero mode is handled in the carrier.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

variable (M : Chart d Ω)

def thetaWeight (z : Ω) :=
  Real.sqrt (M.ρ z ^ (d-1)) / Real.sqrt (M.bessel z ^ (d-1))

theorem theta_bound (z : Ω) : ‖thetaWeight M z‖ ≤ 1 := by
  have hp := Real.sqrt_pos.mpr (pow_pos (M.bessel_pos z) (d-1))
  rw [thetaWeight, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le)]
  exact (div_le_one hp).mpr (Real.sqrt_le_sqrt
    (pow_le_pow_left₀ (M.nonneg z) (rho_le_bessel M z) _))

def thetaSymbol : M.Symbol where
  g := thetaWeight M
  mem := by
    have hm := M.meas
    have ht : Measurable (thetaWeight M) := by unfold thetaWeight Chart.bessel; fun_prop
    apply memLp_top_of_bound ht.aestronglyMeasurable 1
    exact .of_forall (theta_bound M)
  even z := by simp only [thetaWeight, Chart.bessel, M.even]

def theta : M.X →L[ℝ] M.X := M.act (thetaSymbol M)

theorem theta_ae (x : M.X) : ∀ᵐ z ∂M.μ,
    (theta M x).val z = thetaWeight M z • x.val z :=
  M.act_ae (thetaSymbol M) x

theorem theta_half (hd : 1 ≤ d) (x : M.X) : theta M (M.half x) = bridge M x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [theta_ae M (M.half x), M.half_ae x, bridge_ae M x] with z ht hh hb
  have he : Real.sqrt (M.bessel z ^ d) =
      Real.sqrt (M.bessel z ^ (d-1)) * Real.sqrt (M.bessel z) := by
    rw [← Real.sqrt_mul (pow_nonneg (M.bessel_pos z).le _), ← pow_succ, Nat.sub_add_cancel hd]
  rw [ht,hh,hb,smul_smul,thetaWeight,he,Real.sqrt_inv]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

theorem theta_heat (ν : MMSM.RealViscosity) (t : ℝ) (x : M.X) :
    theta M (M.S ν t x) = M.S ν t (theta M x) :=
  commute M (thetaSymbol M) (M.freeSymbol ν t) x

theorem unpack_theta (x : M.X) : ∀ᵐ w ∂M.μ,
    inputWeight d M.ρ w • (theta M x).val w = inputWeight d M.bessel w • x.val w := by
  have hg : M.good x.val := x.property
  filter_upwards [hg,theta_ae M x] with w hw ht
  rw [ht]
  by_cases he : M.ρ w = 0
  · rw [hw.2.2 he, smul_zero, smul_zero, smul_zero]
  have hr := Real.sqrt_pos.mpr (pow_pos (lt_of_le_of_ne (M.nonneg w) (Ne.symm he)) (d-1))
  have hc : inputWeight d M.ρ w * thetaWeight M w = inputWeight d M.bessel w := by
    rw [inputWeight,thetaWeight,inputWeight,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  rw [smul_smul,hc]

variable {M}

theorem mixed_theta (P : ProductFacts M) (hd : 1 ≤ d) (x y : M.X) :
    mixedFlux P (theta M x) y = graphFlux P x y := by
  clear hd
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [mixedFlux_ae P (theta M x) y, graphFlux_ae P x y] with z hx hy
  rw [hx,hy]
  have ht : productTransport M M.ρ M.bessel (theta M x) y z =ᵐ[M.μ]
      productTransport M M.bessel M.bessel x y z := by
    filter_upwards [unpack_theta M x] with w hw
    unfold productTransport
    rw [hw]
  rw [productCoeff, productCoeff, integral_congr_ae ht]

end MMSMPhysical.LocalNative.Deterministic
end

