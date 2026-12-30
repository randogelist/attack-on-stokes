import CollatzDeltaOne.Positive.SharpBound
import CollatzDeltaOne.FixedNaturalDensity.main

/-! The numerical result for the ordinary, unaccelerated map.
The strict comparison and finite-witness conversion follow Trimmed.Bound. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp
open Filter Topology FixedNaturalDensity
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def denomAt (k : ℕ) : ℕ := 3 * 2^(2 * 3^(k-1))

def denominator : ℕ := denomAt depth

private theorem strict_test (p : ℕ) :
    1 / ((3 * 2^p : ℕ) : ℝ) < 1 / (16 * (2:ℝ)^p) / drift := by
  have hd : drift ≤ 1/6 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  push_cast
  have hp : (0:ℝ) < 2^p := by positivity
  have h := drift_pos
  rw [lt_div_iff₀ h, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd hp.le,hp]

theorem denom_pos (k : ℕ) : 0 < denomAt k := by
  unfold denomAt
  positivity

theorem denominator_pos : 0 < denominator := denom_pos depth

theorem recip_lt (k : ℕ) : 1 / (denomAt k : ℝ) < floorAt k :=
  strict_test (2 * 3^(k-1))

theorem reciprocal_lt_floor : 1 / (denominator : ℝ) < floorAt depth :=
  recip_lt depth

-- Split the variable denominator before applying the finite witness test.
-- This keeps the fixed powers out of the cast and successor rewrites.
theorem witnesses_of_limit (D : ℕ) {δ : ℝ} (hd : 0 < D)
    (hl : 1 / (D : ℝ) < δ) (ht : Tendsto share atTop (𝓝 δ)) :
    ∀ᶠ X : ℕ in atTop, ∃ T : ℕ, X < D * (witnessed X T).card := by
  cases D with
  | zero => exact (Nat.not_lt_zero 0 hd).elim
  | succ d =>
    rw [Nat.cast_succ] at hl
    filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (lt_mem_nhds hl)] with X hx hs
    exact (share_iff_witnessed d X hx).mp hs

theorem ordinary_witnesses :
    ∀ᶠ X : ℕ in atTop, ∃ T : ℕ, X < denominator * (witnessed X T).card := by
  obtain ⟨_,δ,hl,_,ht⟩ := main
  exact witnesses_of_limit denominator denominator_pos (reciprocal_lt_floor.trans_le hl) ht


theorem closed_form (k : ℕ) :
    floorAt k = 1 / (8 * Real.log (4/3) * (4:ℝ)^(3^(k-1))) := by
  unfold floorAt drift
  rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  rw [div_div]
  congr 1
  <;> ring

/-- All input definitions exposed in the theorem statement. -/
theorem ordinary_density :
    ∃ δ : ℝ,
      1 / (8 * Real.log (4/3) * (4:ℝ)^(3^((2:ℕ)^493253-1))) ≤ δ ∧
      δ ≤ 1 ∧ Tendsto (fun X : ℕ =>
        (DensityCounts.count (fun n => 0 < n ∧ ∃ k, CollatzDensity.ordinaryOrbit k n = 1)
          (X+1) : ℝ) / X) atTop (𝓝 δ) := by
  obtain ⟨_,δ,hd,hu,ht⟩ := main
  rw [closed_form, depth] at hd
  exact ⟨δ,hd,hu,ht⟩

theorem positive_prefix_limit :
    0 < denominator ∧ ∃! δ : ℝ, 1 / (denominator:ℝ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨_,δ,hd,hu,ht⟩ := main
  refine ⟨denominator_pos,δ,⟨reciprocal_lt_floor.trans_le hd,hu,ht⟩,?_⟩
  intro b hb
  exact tendsto_nhds_unique hb.2.2 ht

#print axioms ordinary_density
#print axioms ordinary_witnesses
#print axioms positive_prefix_limit
end CollatzDeltaOne.Positive.Sharp
end
