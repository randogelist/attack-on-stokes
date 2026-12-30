import CollatzPrefixCount.Spine.Dyadic
import CollatzDeltaOne.Spine.Assemble
import CollatzDeltaOne.Spine.RawMix
import CollatzDeltaOne.Spine.Abel
import CollatzReciprocalSummability20Bridge

/-! The fixed basin of 1 and its complement use the same positive starts
through X. The list count excludes its right endpoint, hence X + 1. -/
set_option autoImplicit false
open Filter Topology ConditionalClosure ConditionalClosure.Reciprocal20

namespace CollatzDensity

def COLLATZ_FIXED_NATURAL_DENSITY : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
    Tendsto (fun X : ℕ =>
      (DensityCounts.count (Predecessor 1) (X + 1) : ℝ) / (X : ℝ)) atTop (𝓝 δ) ∧
    Tendsto (fun X : ℕ =>
      (prefixCount (OrbitTail 1) X : ℝ) / (X : ℝ)) atTop (𝓝 (1 - δ))

end CollatzDensity

namespace CollatzUniformPrefixBound
open CollatzDeltaOne

/-- Weakening the exponent does not change the histogram constant. -/
theorem cubic_histogram (h : Periods.DyadicHistogram 5002) :
    Periods.DyadicHistogram 3 := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B, fun j => ?_⟩
  have hp : (1 : ℕ) ≤ 2^j := Nat.succ_le_of_lt (by positivity)
  have hpow : ((2 : ℕ)^j)^3 ≤ (2^j)^5002 :=
    Nat.pow_le_pow_right hp (by decide : (3 : ℕ) ≤ 5002)
  exact (Nat.mul_le_mul_right (Periods.discrepancy (2^j)) hpow).trans (hB j)

theorem shell_of_histogram (h : Periods.DyadicHistogram 5002) :
    CollatzDeltaOne.Inverse.ShellMix := by
  obtain ⟨D,hD,hm⟩ := integer_to_mix (Periods.integer_of_histogram (cubic_histogram h))
  exact CollatzDeltaOne.Inverse.shell_of_raw (CollatzDeltaOne.Inverse.raw_of_mix hD hm)

/-- A finite termination check through Y identifies the complement at
every cutoff. For Y = 1 the check is just the zeroth iterate. -/
theorem partition_counts (Y X : ℕ) (hY : 1 ≤ Y)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ Y → CollatzAP.Terminates m) :
    DensityCounts.count hit (X + 1) + prefixCount (OrbitTail Y) X = X := by
  classical
  have he : (Finset.Icc 1 X).filter (OrbitTail Y) =
      (Finset.Icc 1 X).filter (fun n => ¬ CollatzDensity.Predecessor 1 n) := by
    apply Finset.filter_congr
    intro n hn
    have hp : 0 < n := (Finset.mem_Icc.mp hn).1
    constructor
    · rintro ⟨_,ht⟩ ⟨_,ho⟩
      obtain ⟨k,hk⟩ := (CollatzDensity.terminates_iff_ordinary n).mpr ho
      have hlt := ht k
      rw [hk] at hlt
      exact (not_lt_of_ge hY) hlt
    · intro h
      refine ⟨hp, fun k => ?_⟩
      by_contra! hle
      have hm := hsmall _ (CollatzDensity.orbit_positive k n hp) hle
      exact h ⟨hp, (CollatzDensity.terminates_iff_ordinary n).mp
        (CollatzAP.terminates_of_meets (CollatzAP.meets_orbit k n) hm)⟩
  rw [← hits_count]
  unfold CollatzDeltaOne.Inverse.hits prefixCount
  rw [he, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
  omega

theorem tail_limit_of_share {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ))
    (Y : ℕ) (hY : 1 ≤ Y)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ Y → CollatzAP.Terminates m) :
    Tendsto (fun X : ℕ => (prefixCount (OrbitTail Y) X : ℝ) / (X : ℝ))
      atTop (𝓝 (1 - δ)) := by
  have hsub : Tendsto (fun X : ℕ => 1 - share X) atTop (𝓝 (1 - δ)) :=
    tendsto_const_nhds.sub ht
  apply hsub.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hx : (X : ℝ) ≠ 0 := by positivity
  have hsum : (DensityCounts.count hit (X + 1) : ℝ) +
      (prefixCount (OrbitTail Y) X : ℝ) = (X : ℝ) := by
    exact_mod_cast partition_counts Y X hY hsmall
  unfold share
  rw [sub_eq_iff_eq_add, ← add_div, add_comm, hsum, div_self hx]

/-- Every checked initial interval bounds the missing share using the
same constant as the uniform prefix estimate. -/
theorem fixed_error_of_prefix {C g δ : ℝ} (hb : PrefixTailBound C g)
    (ht : Tendsto share atTop (𝓝 δ)) (Y : ℕ) (hY : 1 ≤ Y)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ Y → CollatzAP.Terminates m) :
    1 - δ ≤ C * (Y : ℝ) ^ (-g) := by
  apply le_of_tendsto (tail_limit_of_share ht Y hY hsmall)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  exact (div_le_iff₀ hx).mpr (hb Y X hY)

theorem fixed_of_histogram (h : Periods.DyadicHistogram 5002) :
    CollatzDensity.COLLATZ_FIXED_NATURAL_DENSITY := by
  obtain ⟨A,_,ha,hu,ht⟩ := density_of_shell (shell_of_histogram h)
  refine ⟨A / drift, div_nonneg ha drift_pos.le, hu, ht,
    tail_limit_of_share ht 1 le_rfl ?_⟩
  intro m hm hm1
  have he : m = 1 := by omega
  exact ⟨0, he⟩

end CollatzUniformPrefixBound
