import Spine.Bridges.DimensionalAdmission
import Spine.Bridges.DissipationObstruction

namespace AttackOnStokes.Bridges.D3_QFB.Admission
open MeasureTheory Set HighFrequency
open scoped ENNReal

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] {μ : Measure Ω}
    (ρ : Ω → ℝ) (j : ℕ) (K : ℝ)

/-- The high part is the physical homogeneous critical energy above K in dimension j+5. -/
def high (u : Ω → V) : ℝ := ∫ k in {k | K < ρ k}, ρ k^(j+3)*‖u k‖^2 ∂μ

/-- Only the low part can be estimated by one gradient. The exponent is
2(θ−1)=j+1 in dimension j+5. -/
theorem split (hρ : Measurable ρ) (hr : ∀ k, 0 ≤ ρ k) (u : Ω → V)
    (hg : Integrable (fun k => ρ k^2*‖u k‖^2) μ)
    (hc : Integrable (fun k => ρ k^(j+3)*‖u k‖^2) μ) (hK : 0 ≤ K) :
    energy μ ρ (j+3) u ≤ K^(j+1)*energy μ ρ 2 u + high (μ:=μ) ρ j K u := by
  let L : Set Ω := {k | ρ k ≤ K}
  have hL : MeasurableSet L := measurableSet_le hρ measurable_const
  have comp : Lᶜ = {k | K < ρ k} := by ext k; simp [L]
  unfold energy high
  rw [← integral_add_compl hL hc,comp]
  apply add_le_add_left
  calc (∫ k in L, ρ k^(j+3)*‖u k‖^2 ∂μ) ≤ ∫ k in L, K^(j+1)*(ρ k^2*‖u k‖^2) ∂μ := by
         apply integral_mono_ae hc.integrableOn ((hg.const_mul _).integrableOn)
         filter_upwards [ae_restrict_mem hL] with k hk
         rw [show j+3=j+1+2 by omega,pow_add,mul_assoc]
         exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr k) hk _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
       _ ≤ ∫ k, K^(j+1)*(ρ k^2*‖u k‖^2) ∂μ := by
         exact setIntegral_le_integral (hg.const_mul _) (.of_forall fun k => by positivity)
       _ = _ := integral_const_mul _ _

/-- A strictly sufficient time-averaged high-frequency budget produces
a small critical trace on any prescribed full-measure trace set. -/
theorem above_four {E ε ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hρ : Measurable ρ) (hr : ∀ k, 0 ≤ ρ k) (u : ℝ → Ω → V) (P : ℝ → Prop)
    (good : ∀ᵐ r ∂volume.restrict (Ioo 0 δ), P r)
    (hg : ∀ᵐ r ∂volume.restrict (Ioo 0 δ), Integrable (fun k => ρ k^2*‖u r k‖^2) μ)
    (hc : ∀ᵐ r ∂volume.restrict (Ioo 0 δ), Integrable (fun k => ρ k^(j+3)*‖u r k‖^2) μ)
    (gi : IntegrableOn (fun r => energy μ ρ 2 (u r)) (Ioo 0 δ))
    (hi : IntegrableOn (fun r => high (μ:=μ) ρ j K (u r)) (Ioo 0 δ))
    (diss : 2*ν*(∫ r in Ioo 0 δ, energy μ ρ 2 (u r)) ≤ E)
    (budget : K^(j+1)*(E/(2*ν)) + (∫ r in Ioo 0 δ, high (μ:=μ) ρ j K (u r)) < δ*(ε*ν)^2) :
    ∃ r ∈ Ioo 0 δ, P r ∧ energy μ ρ (j+3) (u r) < (ε*ν)^2 := by
  let g (r : ℝ) := energy μ ρ 2 (u r)
  let h (r : ℝ) := high (μ:=μ) ρ j K (u r)
  let f (r : ℝ) := K^(j+1)*g r+h r
  have grd : (∫ r in Ioo 0 δ, g r) ≤ E/(2*ν) := (le_div_iff₀ (by positivity)).mpr (by simpa only [g,mul_comm (2*ν)] using diss)
  have ih : (∫ r in Ioo 0 δ,f r) < δ*(ε*ν)^2 := by
    dsimp only [f]
    rw [integral_add (gi.const_mul _) hi,integral_const_mul]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left grd (pow_nonneg hK _)) _).trans_lt budget
  obtain ⟨r,hr',⟨hp,hg',hc'⟩,sm⟩ := good_time hδ f (fun r => P r ∧ Integrable (fun k => ρ k^2*‖u r k‖^2) μ ∧ Integrable (fun k => ρ k^(j+3)*‖u r k‖^2) μ)
    ((gi.const_mul _).add hi) (good.and (hg.and hc)) ih
  exact ⟨r,hr',hp,(split ρ j K hρ hr (u r) hg' hc' hK).trans_lt sm⟩

#print axioms split
#print axioms above_four
end
end AttackOnStokes.Bridges.D3_QFB.Admission
