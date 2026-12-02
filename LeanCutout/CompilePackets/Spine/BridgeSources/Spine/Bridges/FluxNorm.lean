import Spine.Bridges.FluxEnergy
import Spine.Bridges.FourierProjection
namespace AttackOnStokes.Bridges.FluxNorm
open MeasureTheory Set FourierTrace FourierProjection
open scoped NNReal ENNReal InnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

/-- Raising raw amplitudes to the unit-norm chart at order r. -/
def weighted (r : ℝ) (u : α → Velocity d) (ξ : α) := M.m ξ^(r/2) • u ξ

theorem weighted_raw (r : ℝ) (u : solenoidal M) (ξ : α) :
    weighted M r (coefficients M r u) ξ = u.1 ξ := by
  rw [weighted,coefficients,smul_smul,← Real.rpow_add (zero_lt_one.trans_le (M.one_le ξ)),show r/2 + -r/2=0 by ring,Real.rpow_zero,one_smul]

theorem raw_measurable (r : ℝ) (u : solenoidal M) : Measurable (coefficients M r u) :=
  (M.meas.pow measurable_const).smul (Lp.stronglyMeasurable u.1).measurable

theorem raw_mem {r : ℝ} (hr : 0 ≤ r) (u : solenoidal M) : MemLp (coefficients M r u) 2 M.μ := by
  apply (Lp.memLp u.1).norm.mono' (raw_measurable M r u).aestronglyMeasurable
  filter_upwards with ξ
  rw [coefficients,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [M.one_le ξ]) _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (M.one_le ξ) (by linarith))

theorem raw_reality (r : ℝ) (u : solenoidal M) : ∀ᵐ ξ ∂M.μ, coefficients M r u (M.reflect ξ)=conjugate d (coefficients M r u ξ) := by
  filter_upwards [u.2] with ξ h
  ext i; simp [coefficients,M.even,h.1 i,Complex.real_smul]

theorem raw_add (r : ℝ) (u v : solenoidal M) :
    coefficients M r (u+v) =ᵐ[M.μ] coefficients M r u + coefficients M r v := by
  filter_upwards [Lp.coeFn_add u.1 v.1] with ξ h
  change M.m ξ^(-r/2) • (u.1+v.1) ξ = _; rw [h]; exact smul_add _ _ _

theorem raw_smul (r c : ℝ) (u : solenoidal M) :
    coefficients M r (c • u) =ᵐ[M.μ] c • coefficients M r u := by
  filter_upwards [Lp.coeFn_smul c u.1] with ξ h
  change M.m ξ^(-r/2) • (c • u.1) ξ = _; rw [h]; exact smul_comm (M.m ξ^(-r/2)) c (u.1 ξ)

theorem square {β V : Type*} [MeasurableSpace β] [NormedAddCommGroup V] (μ : Measure β) (g : β → V) :
    eLpNorm g 2 μ ^ (2:ℕ) = ∫⁻ x, ‖g x‖ₑ ^ (2:ℕ) ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (μ:=μ) (f:=g) (p:=(2:ℝ≥0)) (by norm_num)

private theorem power {ρ : ℝ} (h : 0 < ρ) (e : ℕ) :
    (ρ^2)^(((e:ℝ)/2)/2) = Real.sqrt (ρ^e) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul h.le,← Real.rpow_mul h.le]
  congr 1; push_cast; ring

private theorem drop {ρ : ℝ} (h : 0 < ρ) (e : ℕ) :
    (ρ^2)^(((e:ℝ)/2-1)/2) = Real.sqrt (ρ^e)*ρ⁻¹ := by
  rw [← power h,show ((e:ℝ)/2-1)/2=(e/2)/2+(-1/2) by ring,Real.rpow_add (sq_pos_of_pos h)]
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_mul h.le]; norm_num [Real.rpow_neg_one]

theorem energy_input (ρ : α → ℝ) (hρ : ∀ x, 0 < ρ x) (hm : ∀ x, M.m x = (ρ x)^2) (e : ℕ) (u : solenoidal M) :
    SobolevProduct.energy M.μ ρ e (fun x => ‖coefficients M ((e:ℝ)/2) u x‖ₑ)=‖u‖ₑ^2 := by
  change _ = ‖u.1‖ₑ^2
  rw [Lp.enorm_def,square]; apply lintegral_congr; intro x
  rw [← weighted_raw M ((e:ℝ)/2) u x]
  simp only [weighted,enorm_smul,hm x,power (hρ x),SobolevProduct.factor,Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]

theorem energy_order {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : α → ℝ) (hρ : ∀ x, 0 < ρ x) (hm : ∀ x, M.m x = (ρ x)^2) (e : ℕ) (v : α → V) :
    eLpNorm (fun x => M.m x^(((e:ℝ)/2)/2) • v x) 2 M.μ^2 = SobolevProduct.energy M.μ ρ e (fun x => ‖v x‖ₑ) := by
  rw [square]; apply lintegral_congr; intro x
  simp only [enorm_smul,hm x,power (hρ x),SobolevProduct.factor,Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]

theorem energy_output (ρ : α → ℝ) (hρ : ∀ x, 0 < ρ x) (hm : ∀ x, M.m x = (ρ x)^2) (e : ℕ) (v : α → Velocity d) :
    eLpNorm (weighted M ((e:ℝ)/2-1) v) 2 M.μ^2 = FluxEnergy.forceEnergy M.μ ρ e v := by
  rw [square]; apply lintegral_congr; intro x
  simp only [weighted,enorm_smul,hm x,drop (hρ x),Real.enorm_eq_ofReal (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (hρ x).le)),ENNReal.ofReal_mul (Real.sqrt_nonneg _),SobolevProduct.factor]

#print axioms energy_input
#print axioms energy_output
end
end AttackOnStokes.Bridges.FluxNorm