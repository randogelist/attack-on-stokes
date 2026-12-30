import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Fixed.Spine.Basin
import CollatzDeltaOne.Fixed.Spine.Finite
import CollatzDeltaOne.Fixed.Spine.Cert

/-! Fixed target 1 for the ordinary Collatz map. Limit existence, strict
positivity, and equality to one have separate interfaces. -/
namespace CollatzDeltaOne.Fixed
open Filter Topology CollatzDensity
set_option autoImplicit false

noncomputable def deltaOne : ℝ := Classical.choose prefix_limit

theorem limits :
    0 ≤ deltaOne ∧ deltaOne ≤ 1 ∧ Tendsto share atTop (𝓝 deltaOne) ∧
      Tendsto badShare atTop (𝓝 (1 - deltaOne)) := by
  obtain ⟨hn, hu, ht⟩ := Classical.choose_spec prefix_limit
  exact ⟨hn, hu, ht, bad_limit ht⟩

theorem limit_unique {d : ℝ} (h : Tendsto share atTop (𝓝 d)) : deltaOne = d :=
  tendsto_nhds_unique limits.2.2.1 h

/-- The same constant determines the limit of finite inverse layers at 4. -/
theorem mass_limit : Tendsto Inverse.mass atTop (𝓝 (deltaOne * drift)) := by
  obtain ⟨A, ha, _, _, ht⟩ := density_limit
  rw [limit_unique ht, div_mul_cancel₀ _ drift_pos.ne']
  exact ha

/-- Only the predecessor bound at the single target 1 is needed here. -/
theorem main (h : DensityCounts.PositiveLower (Predecessor 1)) :
    COLLATZ_POSITIVE_NATURAL_DENSITY :=
  ⟨deltaOne, positive_of_lower h limits.2.2.1, limits.2.1, limits.2.2.1⟩

theorem of_predecessor_density (h : PredecessorDensity) :
    COLLATZ_POSITIVE_NATURAL_DENSITY :=
  main (h 1 (by decide) (by decide))

theorem positive_iff : COLLATZ_POSITIVE_NATURAL_DENSITY ↔ 0 < deltaOne := by
  constructor
  · rintro ⟨d, hd, _, ht⟩
    rw [limit_unique ht]
    exact hd
  · intro hp
    exact ⟨deltaOne, hp, limits.2.1, limits.2.2.1⟩

theorem positive_iff_finite :
    COLLATZ_POSITIVE_NATURAL_DENSITY ↔ ∃ d : ℝ, 0 < d ∧ WitnessFloor d := by
  rw [positive_iff]
  constructor
  · intro hp
    exact ⟨deltaOne, hp, (floor_iff limits.2.2.1).mpr le_rfl⟩
  · rintro ⟨d, hd, hw⟩
    exact hd.trans_le ((floor_iff limits.2.2.1).mp hw)

theorem explicit_iff_finite :
    COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ WitnessFloor lower := by
  rw [floor_iff limits.2.2.1]
  constructor
  · rintro ⟨_, d, hd, _, ht⟩
    rw [limit_unique ht]
    exact hd
  · intro h
    exact ⟨lower_pos, deltaOne, h, limits.2.1, limits.2.2.1⟩

theorem one_iff (hp : PredecessorDensity) : deltaOne = 1 ↔ OrdinaryCollatz :=
  one_iff_ordinary limits.2.2.1 hp

theorem one_iff_finite : deltaOne = 1 ↔ WitnessFloor 1 := by
  rw [floor_iff limits.2.2.1]
  exact ⟨fun h => h.ge, fun h => le_antisymm limits.2.1 h⟩

theorem signed_limit_at_one :
    Tendsto Inverse.signed atTop (𝓝 (deltaOne * drift)) := by
  obtain ⟨A, hs, ha⟩ := Inverse.limits_of_shell shell_mix
  rw [tendsto_nhds_unique mass_limit ha]
  exact hs

theorem fixed_error :
    ∃ C : ℝ, ShellBound C ∧ ∀ m Y T : ℕ, 4 ≤ m → 2^m ≤ 3*Y →
      witnessedMass Y T - upperMass Y - C / (m : ℝ)^2 ≤ 2 * (deltaOne * drift) := by
  obtain ⟨C, hc⟩ := shell_bound_of_mix shell_mix
  exact ⟨C, hc, fun _ _ T hm hy => finite_bound hc signed_limit_at_one hm hy T⟩

#print axioms limits
#print axioms main
#print axioms one_iff
#print axioms of_single_interval
#print axioms fixed_error

end CollatzDeltaOne.Fixed
