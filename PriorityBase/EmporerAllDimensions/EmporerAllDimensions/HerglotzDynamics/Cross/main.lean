import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX36
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.Readings
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BinaryEnergy

/-! BX33–BX38. Joint endpoint for a family supplied with disk-count limits
and coverage, a block decomposition, and classes satisfying the named
closure properties. These are mathematical inputs, not new global axioms. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross
open Filter Topology
open scoped Classical

/-- All conclusions use the same test table and the same column labels. -/
theorem EMPORER_HERGLOTZ_CROSS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : LocationData) (B : Blocks H) (A : RankClasses) :
    (D.Line ↔ Tendsto (fun t => shift^[t] (origin D.rows)) atTop (𝓝 basePoint)) ∧
    (D.Line ↔ Tendsto (fun t => sample (shift^[t] (origin D.rows))) atTop (𝓝 0)) ∧
    (D.Line ↔ ∀ z, Tendsto (fun t => B.proj (frame D.rows t) z) atTop (𝓝 0)) ∧
    (D.Line ↔ finiteProfile A D.flags 1 = 0) ∧
    (∀ p : ℝ, 0 < p → finiteProfile A D.flags p ^ p = baseMass D.flags) ∧
    Tendsto (finiteProfile A D.flags) atTop (𝓝 (badFlag D.flags)) ∧
    uniformProfile A D.flags = badFlag D.flags + (if A.P = A.N then 0 else 2) ∧
    Tendsto (fun p => uniformProfile A D.flags - finiteProfile A D.flags p)
      atTop (𝓝 (if A.P = A.N then (0 : ℝ) else 2)) :=
  ⟨D.line_iff_orbit, D.line_iff_sample, B.line_iff_strong D, D.line_iff_profile A,
    fun _ hp => finiteProfile_power A D.flags hp, finiteProfile_limit A D.flags,
    uniformProfile_eq A D.flags, class_jump A D.flags⟩

#print axioms sample_binary
/-- Equations (75), (76), (84) and (85) with exactly one location record.
The additional inputs are the rank distribution and a uniform sampling error. -/
theorem CROSS_ENERGY (D : LocationData) (A : RankClasses) (rank : ℕ → ℕ)
    (hf : HeatFrequencies rank (fun _ => 0) rankWeight)
    (hs : ∀ N : ℕ, |dyadicNorm (tape rank D) N -
      ∑ l ∈ Finset.range N, sampled rank D l| ≤ 3) :
    (D.Line ↔ finiteProfile A D.flags 1 = 0) ∧
    Tendsto (fun X : ℕ => sampleEnergy (tape rank D) X / (X : ℝ))
      atTop (𝓝 (finiteProfile A D.flags 1 ^ 2)) ∧
    finiteProfile A D.flags 1 ^ 2 ≤ sample (chart (binaryCube (frozen D.flags))) ∧
    sample (chart (binaryCube (frozen D.flags))) ≤ 8 * finiteProfile A D.flags 1 ^ 2 := by
  refine ⟨D.line_iff_profile A, ?_⟩
  have he : finiteProfile A D.flags 1 = baseMass D.flags := by
    simpa using finiteProfile_eq A D.flags (by norm_num : (0 : ℝ) < 1)
  rw [he, sample_binary]
  exact ⟨tape_energy rank D hf hs, reading_mass D.flags⟩

#print axioms reading_mass
#print axioms CROSS_ENERGY
#print axioms reading_gap
#print axioms LocationData.line_iff_orbit
#print axioms logCut_iff_limsup_lt
#print axioms logBound_iff_of_dichotomy
#print axioms Blocks.iterated_compression
#print axioms Blocks.lift
#print axioms Blocks.transient_norm
#print axioms observed_moment
#print axioms uniformProfile_eq
#print axioms tape_energy
#print axioms finiteCost_limit
#print axioms mass_gap
#print axioms profile_one_injective
#print axioms EMPORER_HERGLOTZ_CROSS

end EmporerAllDimensions.HerglotzDynamics.Cross
end
