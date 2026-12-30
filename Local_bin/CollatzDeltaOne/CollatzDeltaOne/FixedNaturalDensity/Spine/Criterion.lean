import CollatzDeltaOne.FixedNaturalDensity.Spine.Limit

/-! Strict positivity needs a single uniform floor on unboundedly
many finite layers. The denominator is chosen before the depth. -/
namespace CollatzDeltaOne.FixedNaturalDensity
open Filter Topology
set_option autoImplicit false

def layerSum (t : ℕ) : ℚ := ∑ n ∈ Inverse.layer t, (n : ℚ)⁻¹

def LayerFloor : Prop :=
  ∃ d : ℕ, ∀ N : ℕ, ∃ t ≥ N, 1 / ((d : ℚ) + 1) < layerSum t

theorem positive_iff_frequent {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    0 < a ↔ ∃ d : ℕ, ∀ N : ℕ, ∃ t ≥ N, 1 / ((d : ℝ) + 1) < f t := by
  constructor
  · intro ha
    obtain ⟨d,hd⟩ := exists_nat_gt (1 / a)
    have hb : 1 / ((d : ℝ) + 1) < a := by
      apply (div_lt_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mpr
      rw [mul_comm]
      exact (div_lt_iff₀ ha).mp (hd.trans (lt_add_of_pos_right _ zero_lt_one))
    refine ⟨d, ?_⟩
    intro N
    exact ((eventually_ge_atTop N).and (hf.eventually (lt_mem_nhds hb))).exists
  · rintro ⟨d,h⟩
    by_contra! hle
    have hb : a < 1 / ((d : ℝ) + 1) := hle.trans_lt (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds hb))
    obtain ⟨t,ht,hu⟩ := h N
    have hv : f t < 1 / ((d : ℝ) + 1) := hN t ht
    exact (not_lt_of_ge hv.le) hu

private theorem floor_cast (d t : ℕ) :
    1 / ((d : ℚ) + 1) < layerSum t ↔ 1 / ((d : ℝ) + 1) < Inverse.mass t := by
  have he : (layerSum t : ℝ) = Inverse.mass t := by
    unfold layerSum Inverse.mass
    push_cast
    <;> rfl
  have hcast : ((1 / ((d : ℚ) + 1) : ℚ) : ℝ) < (layerSum t : ℝ) ↔
      1 / ((d : ℚ) + 1) < layerSum t := Rat.cast_lt
  rw [← hcast, he]
  push_cast
  <;> rfl

theorem positive_iff_layer :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ LayerFloor := by
  obtain ⟨δ,hd,_⟩ := unique_limit
  rw [positive_iff_limit hd.2.2.1 hd.2.1]
  have hm := positive_iff_frequent hd.2.2.2
  unfold LayerFloor
  simp only [floor_cast]
  refine Iff.trans ?_ hm
  constructor
  · exact fun h => mul_pos h drift_pos
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn drift_pos.le)) h

end CollatzDeltaOne.FixedNaturalDensity
