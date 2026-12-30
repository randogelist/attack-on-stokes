import CollatzUniformPrefixBound
import CollatzUniformMinimumTail
import CollatzUniformPrefixBound.Spine.Parity
import CollatzUniformPrefixBound.Spine.Primitive
import CollatzUniformPrefixBound.Spine.FixedDensity
import CollatzPrefixCount

/-! PreLean candidate for Leaner 3. The root module contains the original
declaration. Every proof below has a closed type, with no supplied mixing
estimate. No result from a Lean worker is bundled with this source. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace CollatzUniformPrefixBound
open ConditionalClosure ConditionalClosure.Reciprocal20

/-- BXM (28) for each fixed natural power. -/
theorem bxm (m : ℕ) : Joint m :=
  joint_of_primitive m (primitive_decay (m+3))

/-- The arithmetic input to the original prefix theorem. -/
theorem dyadic_histogram : Periods.DyadicHistogram 5002 :=
  histogram_of_joint (bxm 5002)

/-- Frozen target, with no additional parameter. -/
theorem main : ConditionalClosure.Reciprocal20.COLLATZ_UNIFORM_PREFIX_BOUND :=
  CollatzPrefixCount.prefix_bound dyadic_histogram

theorem uniform_minimum_tail : ConditionalClosure.Reciprocal20.COLLATZ_UNIFORM_MINIMUM_TAIL :=
  main

/-- The common histogram also gives a limit for the fixed basin of 1. -/
theorem fixed_natural_density : CollatzDensity.COLLATZ_FIXED_NATURAL_DENSITY :=
  fixed_of_histogram dyadic_histogram

open Filter Topology in
/-- The density is unique and the reciprocal layer mass has the same
limit after rescaling by the drift. -/
theorem fixed_natural_density_unique :
    ∃! δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto CollatzDeltaOne.share atTop (𝓝 δ) ∧
      Tendsto CollatzDeltaOne.Inverse.mass atTop (𝓝 (δ * CollatzDeltaOne.drift)) := by
  obtain ⟨A,hm,ha,hu,ht⟩ :=
    CollatzDeltaOne.density_of_shell (shell_of_histogram dyadic_histogram)
  refine ⟨A / CollatzDeltaOne.drift,
    ⟨div_nonneg ha CollatzDeltaOne.drift_pos.le, hu, ht, ?_⟩, ?_⟩
  · rw [div_mul_cancel₀ _ CollatzDeltaOne.drift_pos.ne']
    exact hm
  · intro δ hd
    exact tendsto_nhds_unique hd.2.2.1 ht

theorem prefix_and_fixed_density :
    ConditionalClosure.Reciprocal20.COLLATZ_UNIFORM_PREFIX_BOUND ∧
      CollatzDensity.COLLATZ_FIXED_NATURAL_DENSITY :=
  ⟨main, fixed_natural_density⟩

open Filter Topology in
theorem fixed_density_estimate :
    ∃ C δ : ℝ, 0 ≤ C ∧ PrefixTailBound C (5001 / 100000) ∧
      0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto CollatzDeltaOne.share atTop (𝓝 δ) ∧
      ∀ Y : ℕ, 1 ≤ Y → (∀ m : ℕ, 0 < m → m ≤ Y → CollatzAP.Terminates m) →
        1 - δ ≤ C * (Y : ℝ) ^ (-(5001 / 100000 : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := main
  obtain ⟨δ,hd,hu,ht,_⟩ := fixed_natural_density
  exact ⟨C,δ,hC,hb,hd,hu,ht,fixed_error_of_prefix hb ht⟩

/-- The explicit positive lower bound needs an additional mass estimate. -/
theorem explicit_density_of_weight (hw : CollatzDeltaOne.CofinalWeight) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  CollatzDeltaOne.of_shell_and_weight (shell_of_histogram dyadic_histogram) hw

theorem uniform_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y X : ℕ, 1 ≤ Y →
      (prefixCount (OrbitTail Y) X : ℝ) ≤
        C * (Y : ℝ)^(-(5001 / 100000 : ℝ)) * (X : ℝ) :=
  main

theorem consequences :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 ∧ Nonempty TaoTailInput := by
  obtain ⟨C,hC,h⟩ := main
  exact of_bx34_count hC h

#print axioms CollatzUniformPrefixBound.main
#print axioms CollatzUniformPrefixBound.uniform_minimum_tail
#print axioms CollatzUniformPrefixBound.fixed_natural_density
#print axioms CollatzUniformPrefixBound.consequences

end CollatzUniformPrefixBound
