import Spine.SunAxisProfile
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The drop of a continuous decreasing profile is a positive, atomless
Stieltjes measure. Identifying its interval masses suffices to replace
all its kernel integrals by integrals against an ordinary density. -/

namespace SteklovOdd

open Set Filter MeasureTheory

def SunDrop (u : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi → μ.real (Ioc l r) = u l - u r

private theorem sun_stieltjes_atomless (F : StieltjesFunction ℝ) (hc : Continuous F) :
    NullSingletonClass F.measure := by
  constructor
  intro x
  rw [F.measure_singleton, ContinuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]
  exact hc.continuousWithinAt

theorem sun_drop_exists {u : ℝ → ℝ} (hc : Continuous u)
    (hu : AntitoneOn u (Icc 0 Real.pi)) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧ NullSingletonClass μ ∧ SunDrop u μ := by
  let v (x : ℝ) := max 0 (min x Real.pi)
  have hv (x : ℝ) : v x ∈ Icc 0 Real.pi :=
    ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_right _ _)⟩
  have hm : Monotone v := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  have ht : Continuous (fun x => -u (v x)) :=
    (hc.comp (continuous_const.max (continuous_id.min continuous_const))).neg
  let F : StieltjesFunction ℝ :=
    ⟨fun x => -u (v x), fun x y h => neg_le_neg (hu (hv x) (hv y) (hm h)),
      fun x => ht.continuousWithinAt⟩
  have hF : Continuous F := ht
  refine ⟨F.measure, inferInstance, sun_stieltjes_atomless F hF, ?_⟩
  · intro l r hl hlr hr
    rw [measureReal_def, F.measure_Ioc]
    change (ENNReal.ofReal (-u (v r) - -u (v l))).toReal = _
    unfold v
    rw [min_eq_left hr, min_eq_left (hlr.trans hr), max_eq_right hl,
      max_eq_right (hl.trans hlr), neg_sub_neg]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hu ⟨hl,hlr.trans hr⟩ ⟨hl.trans hlr,hr⟩ hlr))

variable {u z : ℝ → ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

theorem SunDrop.restrict_eq (h : SunDrop u μ)
    (hi : Integrable z) (hn : ∀ᵐ y, 0 ≤ z y)
    (hp : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi → (∫ x in l..r, z x) = u l-u r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ Real.pi) :
    μ.restrict (Ioc s t) =
      (volume.restrict (Ioc s t)).withDensity (fun x => ENNReal.ofReal (z x)) := by
  apply Measure.ext_of_Ioc
  intro l r _
  rw [Measure.restrict_apply measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc]
  by_cases hh : max l s ≤ min r t
  · have hl := hs.trans (le_max_right l s)
    have hr := (min_le_right r t).trans ht
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hn),
      ← intervalIntegral.integral_of_le hh, hp _ _ hl hh hr, ← h _ _ hl hh hr,
      measureReal_def, ENNReal.ofReal_toReal measure_Ioc_lt_top.ne]
  · simp [Ioc_eq_empty_of_le (le_of_not_ge hh)]

theorem SunDrop.transfer (h : SunDrop u μ)
    (hi : Integrable z) (hn : ∀ᵐ y, 0 ≤ z y)
    (hp : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi → (∫ x in l..r, z x) = u l-u r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ Real.pi)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc s t) μ) :
    IntegrableOn (fun y => f y * z y) (Ioc s t) ∧
      (∫ y in Ioc s t, f y ∂μ) = ∫ y in Ioc s t, f y * z y := by
  let w (y : ℝ) := ENNReal.ofReal (z y)
  have hw : AEMeasurable w (volume.restrict (Ioc s t)) := hi.aemeasurable.restrict.ennreal_ofReal
  have hw' : ∀ᵐ y ∂volume.restrict (Ioc s t), w y < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hh : (fun y => (w y).toReal • f y) =ᵐ[volume.restrict (Ioc s t)] fun y => f y * z y := by
    filter_upwards [ae_restrict_of_ae hn] with y hy
    simp only [w, ENNReal.toReal_ofReal hy, smul_eq_mul, mul_comm]
  unfold IntegrableOn at hf
  rw [h.restrict_eq hi hn hp hs ht] at hf ⊢
  exact ⟨((integrable_withDensity_iff_integrable_smul₀' hw hw').mp hf).congr hh,
    (integral_withDensity_eq_integral_toReal_smul₀ hw hw' f).trans (integral_congr_ae hh)⟩

#print axioms sun_drop_exists
#print axioms SunDrop.transfer

end SteklovOdd
