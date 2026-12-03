import Spine.Bridges.D3_QFB
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace AttackOnStokes.Bridges.D3_QFB.Admission
open MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

/-- A strict integral budget selects a good time on an actual open interval;
any prescribed set of full measure can be imposed simultaneously. -/
theorem good_time {t k : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (P : ℝ → Prop)
    (hi : IntegrableOn f (Ioo 0 t)) (good : ∀ᵐ r ∂volume.restrict (Ioo 0 t), P r)
    (budget : (∫ r in Ioo 0 t, f r) < t*k) : ∃ r ∈ Ioo 0 t, P r ∧ f r < k := by
  by_contra! h
  have lower : ∀ᵐ r ∂volume.restrict (Ioo 0 t), k ≤ f r := by
    filter_upwards [good,ae_restrict_mem measurableSet_Ioo] with r hr hs
    exact h r hs hr
  have cap := integral_mono_ae (integrableOn_const (s:=Ioo (0:ℝ) t) (C:=k) (by simp)) hi lower
  have c : (∫ _ : ℝ in Ioo 0 t, k) = t*k := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal ht.le,smul_eq_mul]
  exact (not_lt_of_ge (c ▸ cap)) budget

/-- At the three-dimensional index θ=1/2, kinetic energy controls
the fourth power of the homogeneous critical norm by gradient energy. -/
theorem spectral_half {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    (ρ : Ω → ℝ) (u : Ω → E) (hρ : ∀ x, 0 ≤ ρ x)
    (hu : MemLp u 2 μ) (hv : MemLp (fun x => ρ x*‖u x‖) 2 μ) :
    (∫ x, ρ x*‖u x‖^2 ∂μ)^2 ≤ (∫ x, ‖u x‖^2 ∂μ)*(∫ x, (ρ x*‖u x‖)^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (.of_forall fun x => norm_nonneg (u x)) (.of_forall fun x => mul_nonneg (hρ x) (norm_nonneg (u x)))
    (by simpa using hu.norm) (by simpa using hv)
  have e : (∫ x, ‖u x‖*(ρ x*‖u x‖) ∂μ) = ∫ x, ρ x*‖u x‖^2 ∂μ := by
    apply integral_congr_ae; exact .of_forall (fun _ => by ring)
  rw [e] at h
  simp only [Real.rpow_two,one_div] at h
  have lhs : 0 ≤ ∫ x, ρ x*‖u x‖^2 ∂μ := integral_nonneg (fun x => mul_nonneg (hρ x) (sq_nonneg _))
  have a : 0 ≤ ∫ x, ‖u x‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have b : 0 ≤ ∫ x, (ρ x*‖u x‖)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have H := pow_le_pow_left₀ lhs h 2
  have root (y : ℝ) (hy : 0 ≤ y) : (y^((2:ℝ)⁻¹))^2 = y := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hy]
    norm_num
  rw [mul_pow,root _ a,root _ b] at H
  exact H

def threeCutoff (E ε ν : ℝ) := E^2/(2*ε^4*ν^5)
def fourCutoff (E ε ν : ℝ) := E/(2*ε^2*ν^3)

/-- Every trace/gradient path with the physical three-dimensional
dissipation and interpolation budgets has a strict subcritical restart
before every time larger than the explicit cutoff. -/
theorem three {E ε ν δ : ℝ} (hE : 0 ≤ E) (hε : 0 < ε) (hν : 0 < ν)
    (hδ : threeCutoff E ε ν < δ)
    (critical gradient : ℝ → ℝ) (P : ℝ → Prop)
    (good : ∀ᵐ r ∂volume.restrict (Ioo 0 δ), P r)
    (hi : IntegrableOn gradient (Ioo 0 δ))
    (diss : 2*ν*(∫ r in Ioo 0 δ, gradient r) ≤ E)
    (interp : ∀ᵐ r ∂volume.restrict (Ioo 0 δ), critical r^4 ≤ E*gradient r) :
    ∃ r ∈ Ioo 0 δ, P r ∧ critical r < ε*ν := by
  have cut : 0 ≤ threeCutoff E ε ν := by unfold threeCutoff; positivity
  have h := (div_lt_iff₀ (by positivity : 0<2*ε^4*ν^5)).mp hδ
  have hstrict : E*(∫ r in Ioo 0 δ,gradient r)<δ*(ε*ν)^4 := by
    have H := mul_le_mul_of_nonneg_left diss hE
    apply (lt_of_mul_lt_mul_left (a:=2*ν) _ (by positivity))
    nlinarith only [H,h]
  have budget : (∫ r in Ioo 0 δ,E*gradient r)<δ*(ε*ν)^4 := (integral_const_mul E _).le.trans_lt hstrict
  obtain ⟨r,hr,⟨hp,he⟩,small⟩ := good_time (cut.trans_lt hδ) (fun r => E*gradient r) (fun r => P r ∧ critical r^4≤E*gradient r)
    (hi.const_mul E) (good.and interp) budget
  refine ⟨r,hr,hp,?_⟩
  by_contra! hbad
  exact (not_lt_of_ge (pow_le_pow_left₀ (mul_nonneg hε.le hν.le) hbad 4)) (he.trans_lt small)

/-- The four-dimensional critical order is exactly one derivative. The
budget and the full-measure trace set alone suffice to locate a small trace. -/
theorem four {E ε ν δ : ℝ} (hE : 0 ≤ E) (hε : 0 < ε) (hν : 0 < ν)
    (hδ : fourCutoff E ε ν < δ) (gradient : ℝ → ℝ) (P : ℝ → Prop)
    (good : ∀ᵐ r ∂volume.restrict (Ioo 0 δ), P r) (hi : IntegrableOn gradient (Ioo 0 δ))
    (diss : 2*ν*(∫ r in Ioo 0 δ, gradient r) ≤ E) :
    ∃ r ∈ Ioo 0 δ, P r ∧ gradient r < (ε*ν)^2 := by
  have cut : 0 ≤ fourCutoff E ε ν := by unfold fourCutoff; positivity
  have h := (div_lt_iff₀ (by positivity : 0<2*ε^2*ν^3)).mp hδ
  apply good_time (cut.trans_lt hδ) gradient P hi good
  apply (lt_of_mul_lt_mul_left (a:=2*ν) _ (by positivity))
  nlinarith only [diss,h]

#print axioms spectral_half
#print axioms three
#print axioms four
end
end AttackOnStokes.Bridges.D3_QFB.Admission
