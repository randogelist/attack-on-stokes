import BTierLeanTreeMirror.MMSM.PrefixTightness
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# MMSM capped-burst tightness bridge

This module packages the historical capped-expectation reduction in the current
B-Tier interfaces.  It proves that a high-mass band, pointwise domination, and
frequently small capped expectations imply prefix tightness.  It does not
construct the evolved surplus observable or prove the capped expectation bound.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

variable {D : Type u} [MeasurableSpace D]

private theorem integrable_cap (μ : Measure D) [IsProbabilityMeasure μ]
    {W : D → ℝ} (hW : Measurable W) (hn : ∀ a, 0 ≤ W a)
    {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun a => min (W a) x) μ := by
  refine (integrable_const x).mono' (hW.min measurable_const).aestronglyMeasurable ?_
  exact ae_of_all _ fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn a) hx)]
    exact min_le_right _ _

/-- The capped expectation bounds the mass of paths that cross the cap. -/
theorem tail_mul_le_cappedMean
    (μ : Measure D) [IsProbabilityMeasure μ]
    {W : D → ℝ} (hW : Measurable W) (hn : ∀ a, 0 ≤ W a)
    {x : ℝ} (hx : 0 ≤ x) :
    μ.real {a | x ≤ W a} * x ≤ ∫ a, min (W a) x ∂μ := by
  have hm : MeasurableSet {a | x ≤ W a} := measurableSet_le measurable_const hW
  have hi : (∫ a : D, ({a | x ≤ W a} : Set D).indicator (fun _ => x) a ∂μ) =
      μ.real {a | x ≤ W a} * x := by
    rw [integral_eq_setToFun,
      setToFun_indicator_const (dominatedFinMeasAdditive_weightedSMul μ) hm
        (measure_ne_top μ _) x, weightedSMul_apply, smul_eq_mul]
  rw [← hi]
  apply integral_mono ((integrable_const x).indicator hm)
    (integrable_cap μ hW hn hx)
  intro a
  by_cases ha : x ≤ W a
  · simp [ha]
  · simp [Set.indicator, ha, le_min (hn a) hx]

/-- One complete capped-burst provider for a projected cutoff family.  The band,
observable, cap, and budget threshold may depend on the requested tolerance. -/
noncomputable def CappedBurstPremise
    (μ : Measure D) (C : Nat → D → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (band : Set D) (W : Nat → D → ℝ) (x : ℝ) (M : Nat),
      0 < x ∧
      μ.real bandᶜ ≤ ε ∧
      (∀ n, Measurable (W n)) ∧
      (∀ n a, 0 ≤ W n a) ∧
      (∀ n a, a ∈ band → W n a < x → C n a ≤ (M : ℝ≥0∞)) ∧
      ∃ᶠ n in atTop, (∫ a, min (W n a) x ∂μ) ≤ ε * x

/-- A capped-burst provider implies the live prefix-tightness endpoint. -/
theorem prefixTightness_of_cappedBurst
    (μ : Measure D) [IsProbabilityMeasure μ]
    (C : Nat → D → ℝ≥0∞)
    (hburst : CappedBurstPremise μ C) :
    PrefixTightness μ C := by
  intro ε hε
  obtain ⟨band, W, x, M, hx, hband, hW, hn, hdom, hfreq⟩ :=
    hburst (ε / 3) (by linarith)
  refine ⟨M, hfreq.mono ?_⟩
  intro n hnth
  change μ.real {a | (M : ℝ≥0∞) < C n a} < ε
  have ht := tail_mul_le_cappedMean μ (hW n) (hn n) hx.le
  have hmass : μ.real {a | x ≤ W n a} ≤ ε / 3 :=
    (mul_le_mul_iff_left₀ hx).mp (ht.trans hnth)
  have hsub : {a | (M : ℝ≥0∞) < C n a} ⊆
      bandᶜ ∪ {a | x ≤ W n a} := by
    intro a ha
    by_cases hmem : a ∈ band
    · right
      exact le_of_not_gt fun hlt =>
        (not_le_of_gt ha) (hdom n a hmem hlt)
    · exact Or.inl hmem
  calc
    μ.real {a | (M : ℝ≥0∞) < C n a} ≤
        μ.real (bandᶜ ∪ {a | x ≤ W n a}) := measureReal_mono hsub
    _ ≤ μ.real bandᶜ + μ.real {a | x ≤ W n a} :=
      measureReal_union_le _ _
    _ < ε := by linarith

/-- Feed one capped-burst provider per outer cutoff into the current action
coverage route.  Domination, escape, and the null trace gap stay explicit. -/
theorem coverage_of_cappedBurst
    (μ : Measure D) [IsProbabilityMeasure μ]
    (model : Model.{u,v} D)
    (B C : Nat → Nat → D → ℝ≥0∞)
    (hbreak : model.regularᶜ ⊆
      (⋃ m, {a | (⨆ n, B m n a) = ∞}))
    (hbelow : ∀ m n a, C m n a ≤ ⨆ j, B m j a)
    (hescape : ∀ m a, (⨆ j, B m j a) = ∞ →
      Tendsto (fun n => C m n a) atTop (𝓝 ∞))
    (hburst : ∀ m, CappedBurstPremise μ (C m))
    (hlift : μ (model.regular \ model.admitted) = 0) :
    CoverageRoute μ model :=
  coverage_of_prefixTightness μ model B C hbreak hbelow hescape
    (fun m => prefixTightness_of_cappedBurst μ (C m) (hburst m)) hlift

end BTierLeanTreeMirror.MMSM
