import CollatzDeltaOne.Prefix

/-! The target is fixed at 1 for every cutoff. The reciprocal mass of
the shortcut layers at 4 determines the very same density. -/
namespace CollatzDeltaOne.FixedNaturalDensity
open Filter Topology
set_option autoImplicit false

def LimitAt (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧
  Tendsto (fun X : ℕ =>
    (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
    atTop (𝓝 δ) ∧
  Tendsto Inverse.mass atTop (𝓝 (δ * drift))

theorem unique_limit : ∃! δ : ℝ, LimitAt δ := by
  obtain ⟨A,hm,ha,hu,ht⟩ := density_limit
  refine ⟨A / drift, ⟨div_nonneg ha drift_pos.le, hu, ht, ?_⟩, ?_⟩
  · rw [div_mul_cancel₀ A drift_pos.ne']
    exact hm
  · intro δ hδ
    exact tendsto_nhds_unique hδ.2.2.1 ht

theorem positive_iff_limit {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) (hu : δ ≤ 1) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ 0 < δ := by
  constructor
  · rintro ⟨d,hd,_,h⟩
    exact hd.trans_eq (tendsto_nhds_unique h ht)
  · intro h
    exact ⟨δ,h,hu,ht⟩

end CollatzDeltaOne.FixedNaturalDensity
