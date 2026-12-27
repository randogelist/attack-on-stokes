import LihWang.WX02.Spine.Stages
import LihWang.WX02.Spine.Transfer
import Mathlib.Tactic.IntervalCases

/-! §44.3, the arithmetic part of the order-seven example.
Counting the injections and establishing the survival weights for the
zero-diagonal matrix are separate tasks. No value of q₇ occurs here. -/

noncomputable section
namespace LihWang.WX02
open Finset

/-- At index i this is choose(7,i+1) times (q_{i+1} − 1). -/
def sevenExcess : ℕ → ℝ
  | 0 => 0
  | 1 => 7 / 72
  | 2 => 301 / 648
  | 3 => 9275 / 10368
  | 4 => 404089 / 466560
  | 5 => 14151991 / 33592320
  | _ => 0

def sevenWeight : ℕ → ℝ
  | 4 => 71 / 4228
  | 5 => 143 / 7160
  | 6 => 1 / 45
  | 7 => 1 / 42
  | _ => 0

set_option maxHeartbeats 800000 in
theorem seven_prefix :
    PrefixBound 6 sevenExcess (fun i => (Nat.choose 6 i : ℝ)) (44 / 1000) := by
  intro l hl hu
  interval_cases l <;>
    norm_num [Finset.sum_range_succ, sevenExcess, Nat.choose]

theorem seven_sum :
    (∑ r ∈ range 8, gainCoeff r * sevenWeight r) =
      (126120183473 : ℝ) / 2670032736000 := by
  norm_num [Finset.sum_range_succ, gainCoeff, sevenWeight]

theorem seven_prefix_scaled {A : Matrix (Fin 7) (Fin 7) ℝ}
    (h : ∀ i < 6, excess (m := 6) A i = d 7 * sevenExcess i) :
    PrefixBound 6 (excess (m := 6) A) (reference 6) (44 / 1000) := by
  intro l hl hu
  have he : (∑ i ∈ range l, excess (m := 6) A i) =
      d 7 * ∑ i ∈ range l, sevenExcess i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => h i ((mem_range.mp hi).trans_le hu)
  rw [he]
  have hb : (∑ i ∈ range l, reference 6 i) =
      d 7 * ∑ i ∈ range l, (Nat.choose 6 i : ℝ) := by
    rw [Finset.mul_sum]
    rfl
  rw [hb, mul_left_comm (44 / 1000 : ℝ) (d 7)]
  exact mul_le_mul_of_nonneg_left (seven_prefix l hl hu) (d_pos 7 (by decide)).le

/-- Both sides of the comparison can be checked without inserting the
full permanent as a matching count. -/
theorem seven_of_data {A : Matrix (Fin 7) (Fin 7) ℝ} (S : Stages A)
    (hcount : ∀ i < 6, excess (m := 6) A i = d 7 * sevenExcess i)
    (hL : 0 ≤ level A S.tilt 7)
    (hw : ∀ r ∈ range 8, sevenWeight r ≤ S.weight r) :
    HalfChord A := by
  have hsum : (∑ r ∈ range 8, gainCoeff r * sevenWeight r) ≤
      ∑ r ∈ range 8, gainCoeff r * S.weight r :=
    Finset.sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_left (hw r hr) (gainCoeff_nonneg r)
  rw [seven_sum] at hsum
  have hE : 47 / 1000 ≤ S.value := by
    change 47 / 1000 ≤ level A S.tilt 7 + ∑ r ∈ range 8, gainCoeff r * S.weight r
    linarith only [hsum, hL]
  have hp : (44 : ℝ) / 1000 ≤ profile A 1 - 1 := by
    linarith only [hE, Real.add_one_le_exp S.value, S.lower]
  exact prefix_to_chord (m := 6) (seven_prefix_scaled hcount) hp

end LihWang.WX02
