-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Zone
public import R7Descent.Paths.Incoming

/-! Charging original starting values to their landing positions without assuming independence. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {x t u k j D B X : ℕ} {S V : Finset ℕ}
open scoped Classical

theorem count_date (hc : k ≤ oddCount x D) : ∃ t ≤ D, oddCount x t = k := by
  induction D with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp [oddCount] at hc ⊢
    omega
  | succ D ih =>
    by_cases he : k = oddCount x (D + 1)
    · exact ⟨D + 1, le_rfl, he.symm⟩
    rw [oddCount] at he hc
    obtain ⟨t, ht, hs⟩ := ih (by omega)
    exact ⟨t, ht.trans (Nat.le_succ _), hs⟩

theorem reciprocal (hx : 2 ^ t ≤ x) (hy : 0 < advance x t) :
    1 / (x : ℝ) ≤ 2 * gain x t / (advance x t : ℝ) := by
  have hp : (0 : ℝ) < x := by exact_mod_cast lt_of_lt_of_le (by positivity) hx
  have ht : 2 ^ t * advance x t ≤ 3 ^ oddCount x t * (2 * x) :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      ((advance_upper x t).trans (Nat.mul_le_mul_left _ (by omega)))
  have he : (2 : ℝ) ^ t * advance x t ≤ 3 ^ oddCount x t * (2 * (x : ℝ)) := by exact_mod_cast ht
  rw [gain]
  field_simp
  linarith only [he]

theorem sources_weight (h : ∀ x ∈ S, ∃ t < D, 2 ^ t ≤ x ∧ oddCount x t = k ∧
    0 < advance x t ∧ advance x t ∈ V ∧ Flag B k (advance x t)) :
    harm S ≤ 4 * ∑ y ∈ V, weight B k k y := by
  choose! z ht hu ho hp hv hf using h
  let y := fun x => advance x (z x)
  rw [harm_groups y hv, mul_sum]
  refine sum_le_sum fun v hvm => ?_
  let A := S.filter fun x => y x = v
  by_cases he : A = ∅
  · change harm A ≤ _
    rw [he, harm, sum_empty]
    exact mul_nonneg (by norm_num) (weight_nn ..)
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨ha', eq⟩ := mem_filter.mp ha
  have flag : Flag B k v := by rw [← eq]; exact hf _ ha'
  have h1 : harm A ≤ ∑ x ∈ A,
      2 * (∑ t ∈ range D, pulse k v x t) / (v : ℝ) := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hs, hx'⟩ := mem_filter.mp hx
    have hy : advance x (z x) = v := hx'
    have hi := single_le_sum (f := pulse k v x) (fun i _ => pulse_nn k v x i)
      (mem_range.mpr (ht x hs))
    rw [show pulse k v x (z x) = gain x (z x) from ite_eq_left ⟨ho x hs, hy⟩] at hi
    have hh := reciprocal (hu x hs) (hp x hs)
    rw [hy] at hh
    exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num))
      (Nat.cast_nonneg v))
  rw [weight_on flag]
  refine h1.trans ?_
  rw [← sum_div, ← mul_sum, sum_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (incoming_bound A D k v) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by ring)) (Nat.cast_nonneg _)

def Stranded (B k x : ℕ) : Prop := ∀ t ≤ 4 * k, Flag B k (advance x t)

def threshold (k u : ℕ) := 2 ^ (4 * k) * (3 * gate k u)

theorem to_zone (hl : threshold k u ≤ X) (hh : X < 3 * threshold k u)
    (hx : X ≤ x) (hx' : x < 2 * X) (ht : t ≤ 4 * k) :
    2 ^ t ≤ x ∧ 0 < advance x t ∧ advance x t ∈ zone k u := by
  have hg := gate_pos k u
  have hp : 2 ^ t ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by decide) ht
  have hv : 2 ^ t * (3 * gate k u) ≤ x :=
    (Nat.mul_le_mul_right _ hp).trans (hl.trans hx)
  have low := Nat.le_of_mul_le_mul_left (hv.trans (state_floor x t)) (by positivity)
  refine ⟨(Nat.le_mul_of_pos_right _ (by omega)).trans hv, by omega, mem_Ico.mpr ⟨low, ?_⟩⟩
  calc
    _ ≤ 2 ^ (4 * k) * x := (state_growth ..).trans (Nat.mul_le_mul_right x hp)
    _ < 2 ^ (4 * k) * (16 * threshold k u) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2 ^ (span k) * (3 * gate k u) := by
      rw [span, show 8 * k + 4 = 4 * k + (4 + 4 * k) by omega, pow_add, pow_add _ 4]
      unfold threshold
      ring

theorem heavy_sources (hj : 1 ≤ j) (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k)
    (hl : threshold k u ≤ X) (hh : X < 3 * threshold k u)
    (hS : ∀ x ∈ S, x ∈ Ico X (2 * X) ∧ Stranded (2 ^ (312 * j)) k x ∧ k ≤ oddCount x (4 * k)) :
    harm S ≤ 2 ^ 34 / (k : ℝ) := by
  refine le_trans (sources_weight (D := 4 * k + 1) (V := zone k u) (k := k)
    (B := 2 ^ (312 * j)) ?_) ?_
  · intro x hx
    obtain ⟨hi, hf, ho⟩ := hS x hx
    obtain ⟨l, r⟩ := mem_Ico.mp hi
    obtain ⟨t, ht, he⟩ := count_date ho
    obtain ⟨h1, h2, h3⟩ := to_zone hl hh l r ht
    exact ⟨t, by omega, h1, he, h2, h3, hf t ht⟩
  · exact (mul_le_mul_of_nonneg_left (weighted_zone hj hk big u)
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

end CollatzLocal.Power
end
