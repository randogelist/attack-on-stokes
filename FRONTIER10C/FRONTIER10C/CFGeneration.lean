import FRONTIER10C.CFLimitProof
import FRONTIER10C.CFArithmetic

/-! A single equivalence works before any choice of input or seed. -/

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology
set_option autoImplicit false

/-- The error bound holds even for the two endpoints and rational tails. -/
theorem cfStage_error (a : CFCode) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |cfStage a τ n - (cfEquiv a).val| ≤ 1 / (Nat.fib (n+1) : ℝ)^2 := by
  rw [cfStage_eq, cfEquiv_val, add_sub_add_left_eq_sub]
  have h := cfPrefix_bound a.2 n hτ (cfFraction_closed (cfShift a.2 n))
  change |cfPrefix a.2 n τ - cfPrefix a.2 n (cfTails a.2 n)| ≤ _ at h
  rw [cfPrefix_chain _ _ (cfTails_step a.2), cfTails_zero] at h
  exact h

theorem cfStage_tendsto (a : CFCode) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (cfStage a τ) atTop (𝓝 (cfEquiv a).val) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) ?_ cfFib_tendsto
  intro n
  rw [Real.dist_eq]
  exact cfStage_error a n hτ

theorem cf_exact_generation : T01 cfEquiv := by
  intro t τ hτ
  have hh : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.2.1.1.le, hτ.2.1.2.le⟩
  have hc (a : CFCode) := cfStage_tendsto a hh
  refine ⟨hc, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := cfEquiv.surjective (⟨x,hx⟩ : {x : ℝ // Irrational x})
    have he : (cfEquiv a).val = x := congrArg Subtype.val ha
    refine ⟨a, he ▸ hc a, ?_⟩
    intro b hb
    exact cfEquiv.injective (Subtype.ext ((tendsto_nhds_unique (hc b) hb).trans he.symm))
  · rintro ⟨a, ha, _⟩
    have he : (cfEquiv a).val = x := tendsto_nhds_unique (hc a) ha
    exact he ▸ (cfEquiv a).property

theorem cf_seed_independence : T04 := by
  intro a τ σ hτ hσ
  have h₁ := cfStage_tendsto a (τ := τ) ⟨hτ.1.le, hτ.2.le⟩
  have h₂ := cfStage_tendsto a (τ := σ) ⟨hσ.1.le, hσ.2.le⟩
  simpa only [sub_self, abs_zero] using (h₁.sub h₂).abs

theorem cf_uniform_fibonacci : T05 cfEquiv := by
  intro t τ hτ n a
  exact cfStage_error a n ⟨hτ.2.1.1.le, hτ.2.1.2.le⟩

theorem TRANSCENDENTAL_IRRATIONAL_GENERATION : T01_T05 :=
  ⟨cfEquiv, cf_exact_generation, cf_finite_transcendence, cf_finite_independence,
    cf_seed_independence, cf_uniform_fibonacci⟩

/-- A single valid seed at a given input suffices for every irrational target. -/
theorem cf_one_seed (t : Input) :
    ∃ τ : ℝ, CFSeed t τ ∧ ∀ x : ℝ, Irrational x ↔
      ∃! a : CFCode, Tendsto (cfStage a τ) atTop (𝓝 x) := by
  obtain ⟨τ,hτ⟩ := cf_seed_exists t
  exact ⟨τ,hτ,(cf_exact_generation t τ hτ).2⟩

end
end FRONTIER10C.DTA
