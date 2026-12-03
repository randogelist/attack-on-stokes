import StrongMeasuremanCylinderBounds

/-! # The mass at infinite budget from the cutoff probabilities

An observable below the physical budget that escapes on every infinite-budget
draw recovers the mass at infinity by either iterated cutoff/threshold limit.
-/

set_option autoImplicit false
open Set Filter MeasureTheory AttackOnStokes.XRegular
open MethbokeAddon.EhrenfestObstruction
open scoped ENNReal Topology

namespace StrongMeasureman
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probability that one observable exceeds a finite threshold. -/
noncomputable def cutoffTailMass (μ : Measure Ω) (C : ℕ → Ω → ℝ≥0∞) (M n : ℕ) : ℝ :=
  μ.real {ω | (M : ℝ≥0∞) < C n ω}

/-- Finite-threshold lower and upper bounds for the two cutoff limits. -/
theorem cutoffTailMass_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → ℝ≥0∞) (C : ℕ → Ω → ℝ≥0∞)
    (hbelow : ∀ n ω, C n ω ≤ K ω)
    (hescape : ∀ ω, K ω = ∞ → Tendsto (fun n ↦ C n ω) atTop (𝓝 ∞)) (M : ℕ) :
      μ.real {ω | K ω = ∞} ≤ liminf (cutoffTailMass μ C M) atTop ∧
        liminf (cutoffTailMass μ C M) atTop ≤ limsup (cutoffTailMass μ C M) atTop ∧
        limsup (cutoffTailMass μ C M) atTop ≤ μ.real {ω | (M : ℝ≥0∞) < K ω} := by
  have hu (n : ℕ) : cutoffTailMass μ C M n ≤ μ.real {ω | (M : ℝ≥0∞) < K ω} :=
    measureReal_mono (fun ω hω ↦ hω.trans_le (hbelow n ω))
  have upper := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hu)
  have lower := isBoundedUnder_of_eventually_ge (f := atTop)
    (Eventually.of_forall (fun n ↦ (measureReal_nonneg : 0 ≤ cutoffTailMass μ C M n)))
  refine ⟨?_, liminf_le_limsup upper lower, limsup_le_of_le lower.isCoboundedUnder_le
    (Eventually.of_forall hu)⟩
  let D (N : ℕ) : Set Ω := {ω | ∀ n ≥ N, (M : ℝ≥0∞) < C n ω}
  have hD : Monotone D := fun _ _ h _ hω n hn ↦ hω n (h.trans hn)
  have hsub : {ω | K ω = ∞} ⊆ ⋃ N, D N := by
    intro ω hω
    exact mem_iUnion.mpr (eventually_atTop.mp
      ((hescape ω hω).eventually (eventually_gt_nhds (ENNReal.natCast_lt_top M))))
  have hlim : Tendsto (fun N ↦ μ.real (D N)) atTop (𝓝 (μ.real (⋃ N, D N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hD)
  apply (measureReal_mono hsub).trans
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro N
  apply le_liminf_of_le upper.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop N] with n hn
  exact measureReal_mono (fun ω hω ↦ hω n hn)

/-- Both one-sided large-cutoff limits recover the same exceptional mass as the threshold grows. -/
theorem cutoffTailMass_two_limits (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → ℝ≥0∞) (C : ℕ → Ω → ℝ≥0∞) (hK : Measurable K)
    (hbelow : ∀ n ω, C n ω ≤ K ω)
    (hescape : ∀ ω, K ω = ∞ → Tendsto (fun n ↦ C n ω) atTop (𝓝 ∞)) :
    Tendsto (fun M ↦ liminf (cutoffTailMass μ C M) atTop) atTop (𝓝 (μ.real {ω | K ω = ∞})) ∧
    Tendsto (fun M ↦ limsup (cutoffTailMass μ C M) atTop) atTop (𝓝 (μ.real {ω | K ω = ∞})) := by
  have bounds := cutoffTailMass_bounds μ K C hbelow hescape
  have tail := tendsto_budget_tail μ K hK
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail
    (fun M ↦ (bounds M).1) (fun M ↦ (bounds M).2.1.trans (bounds M).2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail
    (fun M ↦ (bounds M).1.trans (bounds M).2.1) (fun M ↦ (bounds M).2.2)⟩

/-- Each tolerance may use its own arbitrarily late cutoffs. -/
theorem infiniteBudget_null_iff_frequently_small_cutoffs (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → ℝ≥0∞) (C : ℕ → Ω → ℝ≥0∞) (hK : Measurable K)
    (hbelow : ∀ n ω, C n ω ≤ K ω)
    (hescape : ∀ ω, K ω = ∞ → Tendsto (fun n ↦ C n ω) atTop (𝓝 ∞)) :
    μ {ω | K ω = ∞} = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop, cutoffTailMass μ C M n < ε := by
  constructor
  · intro hn ε hε
    have hlim := tendsto_budget_tail μ K hK
    rw [(measureReal_eq_zero_iff).mpr hn] at hlim
    obtain ⟨M, hM⟩ := (hlim.eventually (eventually_lt_nhds hε)).exists
    refine ⟨M, Frequently.of_forall (fun n ↦ ?_)⟩
    exact lt_of_le_of_lt (measureReal_mono (fun ω hω ↦ hω.trans_le (hbelow n ω))) hM
  · intro hs
    apply (measureReal_eq_zero_iff).mp
    apply le_antisymm _ measureReal_nonneg
    by_contra! hpos
    obtain ⟨M, hM⟩ := hs _ (half_pos hpos)
    have hle := (cutoffTailMass_bounds μ K C hbelow hescape M).1.trans
      (liminf_le_of_frequently_le (hM.mono (fun _ h ↦ h.le))
        (isBoundedUnder_of_eventually_ge (Eventually.of_forall
          (fun n ↦ (measureReal_nonneg : 0 ≤ cutoffTailMass μ C M n)))))
    linarith

/-- Compute a projected-horizon probability under the law of the retained
coefficients. The finite synthesis need only agree with the original field
on the retained modes, almost surely. -/
theorem torus_prefix_tail_eq_marginal {F : Type*} [MeasurableSpace F] (μ : Measure Ω)
    (ν : ℝ) (hν : 0 < ν) (datum : Ω → SmoothDatum) (n M : ℕ)
    (coords : Ω → F) (synth : F → SmoothDatum) (hcoords : AEMeasurable coords μ)
    (hevent : MeasurableSet {x | (M : ℝ≥0∞) < prefixBudgetAction ν hν n (synth x)})
    (hmatch : ∀ᵐ ω ∂μ, ∀ k ∈ SingularClosure.cutoffModes (n + 1),
      SingularClosure.datumFourierCoeff (datum ω).val k =
        SingularClosure.datumFourierCoeff (synth (coords ω)).val k) :
    cutoffTailMass μ (fun j ↦ prefixBudgetAction ν hν j ∘ datum) M n =
      (μ.map coords).real {x | (M : ℝ≥0∞) < prefixBudgetAction ν hν n (synth x)} := by
  unfold cutoffTailMass Measure.real
  rw [Measure.map_apply_of_aemeasurable hcoords hevent]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hmatch] with ω hω
  apply propext
  change ((M : ℝ≥0∞) < prefixBudgetAction ν hν n (datum ω)) ↔
    (M : ℝ≥0∞) < prefixBudgetAction ν hν n (synth (coords ω))
  rw [prefixBudgetAction_congr ν hν n hω]

/-- Both cutoff limits evaluated on the projected-horizon native flow, with the
exceptional mass defined by the original full-datum QFB horizon. -/
theorem torus_prefix_tail_two_limits (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (datum : Ω → SmoothDatum)
    (hB : ∀ n, Measurable (torusBudgetAction ν hν n ∘ datum)) :
    let K := fun ω ↦ ⨆ n, torusBudgetAction ν hν n (datum ω)
    let C := fun n ↦ prefixBudgetAction ν hν n ∘ datum
    Tendsto (fun M ↦ liminf (cutoffTailMass μ C M) atTop) atTop (𝓝 (μ.real {ω | K ω = ∞})) ∧
    Tendsto (fun M ↦ limsup (cutoffTailMass μ C M) atTop) atTop (𝓝 (μ.real {ω | K ω = ∞})) :=
  cutoffTailMass_two_limits μ _ _ (Measurable.iSup hB)
    (fun n ω ↦ (prefixBudgetAction_le ν hν (datum ω) n).trans
      (le_iSup (fun j ↦ torusBudgetAction ν hν j (datum ω)) n))
    (fun ω ↦ prefixBudgetAction_escape_of_torus_sup_eq_top ν hν (datum ω))

/-- The probability-one ordinary regularity test for the native projected horizons. -/
theorem torus_regular_ae_iff_frequently_small_prefix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (datum : Ω → SmoothDatum)
    (hB : ∀ n, Measurable (torusBudgetAction ν hν n ∘ datum)) :
    (∀ᵐ ω ∂μ, Regular3 ν (datum ω).val) ↔ ∀ ε : ℝ, 0 < ε → ∃ M,
      ∃ᶠ n in atTop, cutoffTailMass μ (fun j ↦ prefixBudgetAction ν hν j ∘ datum) M n < ε := by
  have heq : {ω | ¬Regular3 ν (datum ω).val} = {ω | (⨆ n, torusBudgetAction ν hν n (datum ω)) = ∞} := by
    ext ω
    simp [T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν (datum ω), torusBudgetAction]
  rw [ae_iff, heq]
  exact infiniteBudget_null_iff_frequently_small_cutoffs μ _ _ (Measurable.iSup hB)
    (fun n ω ↦ (prefixBudgetAction_le ν hν (datum ω) n).trans
      (le_iSup (fun j ↦ torusBudgetAction ν hν j (datum ω)) n))
    (fun ω ↦ prefixBudgetAction_escape_of_torus_sup_eq_top ν hν (datum ω))

#print axioms torus_prefix_tail_eq_marginal
#print axioms torus_prefix_tail_two_limits
#print axioms torus_regular_ae_iff_frequently_small_prefix
#print axioms infiniteBudget_null_iff_frequently_small_cutoffs
#print axioms cutoffTailMass_two_limits

end StrongMeasureman
