import Spine.Bridges.O6PrefixExhaustion
import Spine.Bridges.CriticalBarrier
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# O6: quantitative fixed-law small-data sector

The critical energy barrier yields a uniform finite cutoff action bound
in every dimension where the physical scalar balance and midpoint
interpolation have been calibrated. The probability bound below uses the
same prescribed law for every viscosity and horizon. It does not imply
zero exceptional mass at a fixed viscosity.

The physical Galerkin family and its same-trace limit realization remain
separate PDE inputs. This module is a proof candidate, not a work-pass
or certification receipt.
-/
set_option autoImplicit false

namespace AttackOnStokes.Bridges.O6SmallDataMeasure
open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM O6PrefixExhaustion

noncomputable section

/-- Uniform action cap from the actual scalar critical balance.
Here r is the critical Sobolev norm, Z the squared one-higher norm,
P the signed nonlinear production, and F the quartic midpoint density.
The strict half-viscosity margin suffices without optimizing constants. -/
theorem small_cutoff_action_cap {H ν D m : ℝ}
    (hH : 0 ≤ H) (hν : 0 < ν) (hD : 0 < D) (hm : 0 ≤ m)
    (small : D*m < ν/2)
    (r Z P F : ℝ → ℝ)
    (hr : ContinuousOn r (Icc 0 H)) (hr0 : ∀ t ∈ Icc 0 H, 0 ≤ r t)
    (hZ : IntegrableOn Z (Icc 0 H)) (hP : IntegrableOn P (Icc 0 H))
    (hZ0 : ∀ t ∈ Icc 0 H, 0 ≤ Z t)
    (diag : ∀ᵐ t ∂volume.restrict (Icc 0 H), P t ≤ D*r t*Z t)
    (balance : ∀ t ∈ Icc 0 H,
      (r t)^2-m^2 = ∫ q in Icc 0 t, 2*(-ν*Z q+P q))
    (mid : ∀ᵐ t ∂volume.restrict (Icc 0 H), F t ≤ (r t)^2*Z t) :
    (∫⁻ t in Icc 0 H, ENNReal.ofReal (F t/ν^3)) ≤ tailCap D := by
  have hZa : ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ Z t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hZ0 t ht
  have b := CriticalBarrier.budget hD.le hm (show D*m < ν by linarith)
    r Z P hr hr0 hZ hP hZa diag balance
  have hzint (t : ℝ) (ht : t ∈ Icc 0 H) :
      0 ≤ ∫ q in Icc 0 t, Z q := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    exact hZ0 q ⟨hq.1,hq.2.trans ht.2⟩
  have hmargin : 0 ≤ 2*(ν-D*m) := by linarith
  have hrb (t : ℝ) (ht : t ∈ Icc 0 H) : (r t)^2 ≤ m^2 :=
    (le_add_of_nonneg_right (mul_nonneg hmargin (hzint t ht))).trans (b t ht)
  have hbudget : (∫ q in Icc 0 H, Z q) ≤ m^2/ν := by
    apply (le_div_iff₀ hν).mpr
    have hh : H ∈ Icc (0:ℝ) H := ⟨hH,le_rfl⟩
    have hb := b H hh
    have hi := mul_le_mul_of_nonneg_right (show ν ≤ 2*(ν-D*m) by linarith)
      (hzint H hh)
    linarith only [hb,hi,sq_nonneg (r H)]
  let g : ℝ → ℝ := fun t => m^2*Z t/ν^3
  have hg : IntegrableOn g (Icc 0 H) := (hZ.const_mul (m^2)).div_const _
  have hgn : ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ g t := by
    filter_upwards [hZa] with t ht
    exact div_nonneg (mul_nonneg (sq_nonneg _) ht) (pow_nonneg hν.le _)
  have hmcap : m ≤ ν/(2*D) := by
    apply (le_div_iff₀ (show 0 < 2*D by positivity)).mpr
    nlinarith only [small]
  have hpow : m^4 ≤ (ν/(2*D))^4 := pow_le_pow_left₀ hm hmcap 4
  calc
    _ ≤ ∫⁻ t in Icc 0 H, ENNReal.ofReal (g t) := by
      apply lintegral_mono_ae
      filter_upwards [mid,ae_restrict_mem measurableSet_Icc] with t hmid ht
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right
        (hmid.trans (mul_le_mul_of_nonneg_right (hrb t ht) (hZ0 t ht)))
        (pow_nonneg hν.le _)
    _ = ENNReal.ofReal (∫ t in Icc 0 H, g t) :=
      (ofReal_integral_eq_lintegral_ofReal hg hgn).symm
    _ ≤ ENNReal.ofReal (m^4/ν^4) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [g]
      rw [integral_div,integral_const_mul]
      calc
        _ ≤ (m^2*(m^2/ν))/ν^3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget (sq_nonneg _))
            (pow_nonneg hν.le _)
        _ = _ := by field_simp [hν.ne'] <;> ring
    _ ≤ tailCap D := by
      unfold tailCap
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (ν/(2*D))^4/ν^4 :=
          div_le_div_of_nonneg_right hpow (pow_nonneg hν.le _)
        _ = _ := by field_simp [hν.ne',hD.ne'] <;> ring

section Physical
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S : Type*} [MeasurableSpace S]

/-- Exact O6 physical prefix predicate, before the admission/readout steps. -/
def PrefixOK (datum : S → Field M) (mid : Field M → ℝ≥0∞)
    (ν : ℝ) : Set S :=
  {a | ∀ n : ℕ, ∃ p : LHPath M ν (datum a),
    action M mid ν p.1 (Icc 0 (horizon n)) < ⊤}

/-- The physical cutoff cap is supplied by the preceding deterministic
barrier after identifying r,Z,P,F with the actual cutoff observables.
No distributional property of the evolved coefficients is assumed. -/
def SmallCutoffCap (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (v : ℕ → S → ℝ → Field M) : Prop :=
  ∀ a : S, charge (datum a) < criticalThreshold D ν →
    ∀ n j : ℕ, cutoffBudget M mid ν v n j a ≤ tailCap D

theorem small_sector_prefix (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (v : ℕ → S → ℝ → Field M)
    (cap : SmallCutoffCap M datum charge mid D ν v)
    (realization : PrefixRealization M datum mid ν v) :
    {a | charge (datum a) < criticalThreshold D ν} ⊆ PrefixOK M datum mid ν := by
  intro a ha n
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt
    (show tailCap D ≠ ⊤ from ENNReal.ofReal_ne_top)
  obtain ⟨p,hp⟩ := realization a n k
    (fun i => ⟨i,le_rfl,(cap a ha n i).trans hk.le⟩)
  exact ⟨p,hp.trans_lt (ENNReal.natCast_lt_top k)⟩

/-- Outer probability of prefix failure: no measurability of the
existential witness event is needed for this upper estimate. -/
theorem prefix_failure_le_initial_moment
    (μ : Measure S) (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (v : ℕ → S → ℝ → Field M)
    (cap : SmallCutoffCap M datum charge mid D ν v)
    (realization : PrefixRealization M datum mid ν v)
    (hcharge : AEMeasurable (fun a => charge (datum a)) μ) :
    μ (PrefixOK M datum mid ν)ᶜ ≤
      (∫⁻ a, charge (datum a) ∂μ) / criticalThreshold D ν := by
  have hsub := small_sector_prefix M datum charge mid D ν v cap realization
  have hpos : criticalThreshold D ν ≠ 0 := by
    unfold criticalThreshold
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hfin : criticalThreshold D ν ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    _ ≤ μ {a | criticalThreshold D ν ≤ charge (datum a)} := by
      apply measure_mono
      intro a ha
      exact le_of_not_gt (fun h => ha (hsub h))
    _ ≤ _ := meas_ge_le_lintegral_div hcharge hpos hfin

/-- The same initial-moment estimate transfers directly to the existing
MMSM section union once the separate uniform QF admission is supplied.
It remains an upper bound, not an assertion that the exception is null. -/
theorem O6_SECTION_FAILURE_LE_INITIAL_MOMENT
    (μ : Measure S) (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (v : ℕ → S → ℝ → Field M)
    (cap : SmallCutoffCap M datum charge mid D ν v)
    (realization : PrefixRealization M datum mid ν v)
    (qf : HilbertConclusion M charge mid D ν)
    (admissible : ∀ a : S, Admissible M (datum a))
    (hcharge : AEMeasurable (fun a => charge (datum a)) μ) :
    μ (sectionUnion M datum charge mid D ν)ᶜ ≤
      (∫⁻ a, charge (datum a) ∂μ) / criticalThreshold D ν := by
  apply le_trans _ (prefix_failure_le_initial_moment M μ datum charge mid D ν
    hD hν v cap realization hcharge)
  apply measure_mono
  intro a ha hp
  exact ha (mem_sectionUnion_of_prefix M datum charge mid D ν qf (admissible a) hp)

end Physical

#check @small_cutoff_action_cap
#check @prefix_failure_le_initial_moment
#check @O6_SECTION_FAILURE_LE_INITIAL_MOMENT

end
end AttackOnStokes.Bridges.O6SmallDataMeasure
