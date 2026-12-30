import NOWHERE_DENSE_SPECTRAL_SET.RemoteEndpoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! R7 antitone fusion receiver for the actual public L² characters.
The stage Gram constraints and positive limit mass are explicit inputs.
No completeness or frequency-selection premise is silently provided. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

/-- Literal continuous Gram integral of the remote exponential characters. -/
def gramMoment {d : ℕ} (Ω : Set (Fin d → ℝ)) (ξ η : Fin d → ℝ) : ℂ :=
  ∫ x in Ω, ⟪exponentialCharacter ξ x, exponentialCharacter η x⟫_ℂ

theorem NDS_Lp_gram {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hf : volume Ω ≠ ⊤) (ξ η : Fin d → ℝ) :
    ⟪(exponentialCharacter_memLp hf ξ).toLp (exponentialCharacter ξ),
      (exponentialCharacter_memLp hf η).toLp (exponentialCharacter η)⟫_ℂ =
      gramMoment Ω ξ η := by
  rw [MeasureTheory.L2.inner_def, gramMoment]
  apply integral_congr_ae
  filter_upwards [(exponentialCharacter_memLp hf ξ).coeFn_toLp,
    (exponentialCharacter_memLp hf η).coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Every frozen continuous Gram entry survives a measurable antitone limit. -/
theorem NDS_gram_tendsto {d : ℕ} (A : ℕ → Set (Fin d → ℝ))
    (hA : Antitone A) (hm : ∀ n, MeasurableSet (A n))
    (hf : volume (A 0) ≠ ⊤) (ξ η : Fin d → ℝ) :
    Tendsto (fun n => gramMoment (A n) ξ η) atTop
      (𝓝 (gramMoment (⋂ n, A n) ξ η)) := by
  have hcont : Continuous (fun x : Fin d → ℝ =>
      ⟪exponentialCharacter ξ x, exponentialCharacter η x⟫_ℂ) :=
    (continuous_exponentialCharacter ξ).inner (continuous_exponentialCharacter η)
  have hbase : IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ)) (A 0) :=
    integrableOn_const hf
  have hi : IntegrableOn (fun x : Fin d → ℝ =>
      ⟪exponentialCharacter ξ x, exponentialCharacter η x⟫_ℂ) (A 0) := by
    apply Integrable.mono' hbase hcont.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by
      simpa only [norm_exponentialCharacter, mul_one] using
        (norm_inner_le_norm (exponentialCharacter ξ x) (exponentialCharacter η x)))
  exact Antitone.tendsto_setIntegral hm hA hi

theorem NDS_gram_zero_of_eventually_zero {d : ℕ}
    (A : ℕ → Set (Fin d → ℝ)) (hA : Antitone A)
    (hm : ∀ n, MeasurableSet (A n)) (hf : volume (A 0) ≠ ⊤)
    (ξ η : Fin d → ℝ)
    (hz : ∀ᶠ n in atTop, gramMoment (A n) ξ η = 0) :
    gramMoment (⋂ n, A n) ξ η = 0 := by
  have hzero : Tendsto (fun n => gramMoment (A n) ξ η) atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)
  exact tendsto_nhds_unique (NDS_gram_tendsto A hA hm hf ξ η) hzero

/-- Attach the actual public L² orthogonality interface to frozen Gram
entries of the decreasing construction. Completeness is not assumed. -/
theorem NDS_orthogonalPair_limit {d : ℕ} (A : ℕ → Set (Fin d → ℝ))
    (Λ : Set (Fin d → ℝ)) (hA : Antitone A)
    (hm : ∀ n, MeasurableSet (A n)) (hf : volume (A 0) ≠ ⊤)
    (hp : 0 < volume (⋂ n, A n))
    (hgram : ∀ ξ ∈ Λ, ∀ η ∈ Λ, ξ ≠ η →
      ∀ᶠ n in atTop, gramMoment (A n) ξ η = 0) :
    orthogonalPair (⋂ n, A n) Λ := by
  have hfin : volume (⋂ n, A n) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (measure_mono (iInter_subset A 0))
  refine ⟨(MeasurableSet.iInter hm).nullMeasurableSet, hp, hfin, ?_⟩
  change ∀ ξ ∈ Λ, ∀ η ∈ Λ, ξ ≠ η →
    ⟪(exponentialCharacter_memLp hfin ξ).toLp (exponentialCharacter ξ),
      (exponentialCharacter_memLp hfin η).toLp (exponentialCharacter η)⟫_ℂ = 0
  intro ξ hξ η hη hne
  rw [NDS_Lp_gram hfin]
  exact NDS_gram_zero_of_eventually_zero A hA hm hf ξ η
    (hgram ξ hξ η hη hne)

#print axioms NDS_Lp_gram
#print axioms NDS_gram_tendsto
#print axioms NDS_gram_zero_of_eventually_zero
#print axioms NDS_orthogonalPair_limit

end NowhereDenseSpectralNative
