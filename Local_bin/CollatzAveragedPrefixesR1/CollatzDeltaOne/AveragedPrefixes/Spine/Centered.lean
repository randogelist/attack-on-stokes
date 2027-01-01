import CollatzDeltaOne.AveragedPrefixes.Spine.Parity
import CollatzDeltaOne.AveragedPrefixes.Spine.Clock

/-! The fixed centered shift is a separate hypothesis. No substitution
of a rounded coefficient for 3 / log (4/3) enters this argument. -/
namespace CollatzDeltaOne.AveragedPrefixes
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

def hitBy (T : ℝ) (x : ℕ) : Prop :=
  ∃ k : ℕ, step^[k] x = 1 ∧ (k : ℝ) ≤ T

def CenteredLaw (δ : ℝ) : Prop :=
  ∀ s : ℝ, Tendsto (fun n : ℕ =>
    (through (hitBy (clock * Real.log (n : ℝ) + s)) n : ℝ) / n) atTop (𝓝 (δ/2))

def earlyRatio (n : ℕ) : ℝ := ((earlyAP clock n).card : ℝ) / n

def centeredDefect (n : ℕ) : ℝ :=
  4 * earlyRatio n ^ 2 * max (1 - 2 * earlyRatio n) 0

private theorem next_by {x : ℕ} (hx : x ≠ 1) (T : ℝ) :
    hitBy (T+1) x ↔ hitBy T (step x) := by
  constructor
  · rintro ⟨k, hk, hu⟩
    cases k with
    | zero => exact False.elim (hx hk)
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      refine ⟨k, hk, ?_⟩
      push_cast at hu
      linarith
  · rintro ⟨k, hk, hu⟩
    refine ⟨k+1, by rw [Function.iterate_succ_apply, hk], ?_⟩
    push_cast
    linarith

private theorem odd_by {T : ℝ} (ht : 1 ≤ T) (j : ℕ) :
    hitBy (T+2) (2*j+1) ↔ hitBy T (3*j+2) := by
  by_cases hj : j = 0
  · subst j
    exact iff_of_true ⟨0, rfl, by push_cast; linarith⟩ ⟨1, rfl, by simpa using ht⟩
  have hn : step (2*j+1) ≠ 1 := by
    unfold step
    split <;> omega
  rw [show T+2 = T+1+1 by ring, next_by (show 2*j+1 ≠ 1 by omega), next_by hn,
    step_odd_pair]

theorem timed_split (n : ℕ) (T : ℝ) (ht : 1 ≤ T) :
    through (hitBy (T+2)) (2*n) = through (hitBy (T+1)) n +
      initial (fun j => hitBy T (3*j+2)) n := by
  apply parity_split
  · intro j
    rw [show T+2 = T+1+1 by ring,
      next_by (show 2*(j+1) ≠ 1 by omega), step_even]
  · exact odd_by ht

private theorem earlyAP_eq (n : ℕ) :
    (earlyAP clock n).card =
      initial (fun j => hitBy (clock * Real.log (n : ℝ) - 76994) (3*j+2)) n := by
  unfold earlyAP initial
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  unfold byTime hitBy
  simp only [Nat.cast_ofNat, le_sub_iff_add_le]

theorem centered_limit {δ : ℝ} (h : CenteredLaw δ) :
    Tendsto earlyRatio atTop (𝓝 (δ/2)) := by
  let T (n : ℕ) := clock * Real.log (n : ℝ) - 76994
  let A (n : ℕ) := through (hitBy (T n + 2)) (2*n)
  let B (n : ℕ) := through (hitBy (T n + 1)) n
  have ha : Tendsto (fun n : ℕ => (A n : ℝ) / ((2*n : ℕ) : ℝ)) atTop (𝓝 (δ/2)) := by
    refine ((h (-76992 - clock * Real.log 2)).comp two_mul_top).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have e : clock * Real.log ((2*n : ℕ) : ℝ) + (-76992 - clock * Real.log 2) =
        T n + 2 := by
      have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hp.ne']
      unfold T
      ring
    simp only [Function.comp_apply, e, A]
  have hb : Tendsto (fun n : ℕ => (B n : ℝ) / n) atTop (𝓝 (δ/2)) := by
    refine (h (-76993)).congr' (Eventually.of_forall fun n => ?_)
    have e : clock * Real.log (n : ℝ) + (-76993) = T n + 1 := by unfold T; ring
    simp only [B, e]
  refine difference_limit (A := A) (B := B) (R := fun n => (earlyAP clock n).card)
    ha hb ?_
  filter_upwards [clock_top.eventually (eventually_ge_atTop (76995 : ℝ))] with n hn
  have ht : 1 ≤ T n := by
    change 76995 ≤ clock * Real.log (n : ℝ) at hn
    unfold T
    linarith
  rw [earlyAP_eq]
  exact timed_split n (T n) ht


def fastRatio (n : ℕ) : ℝ := ((earlySet clock n).card : ℝ) / n

private theorem fast_upper (n : ℕ) :
    (earlySet clock n).card ≤
    through (hitBy (clock * Real.log (n : ℝ) + (-77000))) n := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hi, k, hk, ht⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have he := mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr hl : (0 : ℝ) < x) (Nat.cast_le.mpr hu))
    clock_pos.le
  refine mem_filter.mpr ⟨hi, k, hk, ?_⟩
  push_cast at ht
  linarith

private theorem fast_lower (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    through (hitBy (clock * Real.log (n : ℝ) + (clock * Real.log a - 77000))) n ≤
      (earlySet clock n).card + ⌊a * (n : ℝ)⌋₊ := by
  let m := ⌊a * (n : ℝ)⌋₊
  let S := (Icc 1 n).filter
    (hitBy (clock * Real.log (n : ℝ) + (clock * Real.log a - 77000)))
  have hs : S ⊆ earlySet clock n ∪ Icc 1 m := by
    intro x hx
    obtain ⟨hi, k, hk, ht⟩ := mem_filter.mp hx
    by_cases h : (x : ℝ) ≤ a * n
    · exact mem_union.mpr (.inr (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, Nat.le_floor h⟩))
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hg := Real.log_le_log (mul_pos ha hp) (le_of_not_ge h)
    rw [Real.log_mul ha.ne' hp.ne'] at hg
    have he := mul_le_mul_of_nonneg_left hg clock_pos.le
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨hi, k, hk, ?_⟩))
    push_cast
    linarith
  have hm : (Icc 1 m).card = m := by rw [Nat.card_Icc] <;> omega
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [hm] at hc
  exact hc

/-- Squeeze the start-dependent time by common deadlines on [a*n,n].
The omitted initial segment has at most floor(a*n) elements. -/
theorem fast_limit {δ : ℝ} (h : CenteredLaw δ) :
    Tendsto fastRatio atTop (𝓝 (δ/2)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have ha := half_pos hε
  have hu := Metric.tendsto_nhds.mp (h (-77000)) _ ha
  have hl := Metric.tendsto_nhds.mp (h (clock * Real.log (ε/2) - 77000)) _ ha
  filter_upwards [hu, hl, eventually_gt_atTop (0 : ℕ)] with n up lo hn
  rw [Real.dist_eq, abs_lt] at up lo ⊢
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc := div_le_div_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr (fast_upper n)) hp.le
  have hg := (Nat.cast_le (α := ℝ)).mpr (fast_lower n hn (ε/2) ha)
  rw [Nat.cast_add] at hg
  have hf := Nat.floor_le (mul_nonneg ha.le hp.le)
  have he := div_le_div_of_nonneg_right
    (hg.trans (add_le_add (le_refl _) hf)) hp.le
  rw [add_div, mul_div_cancel_right₀ _ hp.ne'] at he
  unfold fastRatio
  constructor
  · linarith only [lo.1, he]
  · linarith only [up.2, hc, hε]

end
end CollatzDeltaOne.AveragedPrefixes
