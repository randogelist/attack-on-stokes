import OZDI_NONFULL_DENSITY_EQUIVALENCE.Spine.Samples
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-! Division-free estimates for the sample count. -/

namespace Secondgen.Admission.Nonfull

variable {N M g : ℕ}

/-- A union bound with the common denominator retained. -/
private theorem union_bound (h : g + M = N) (b : ℕ) :
    N ^ b * N ≤ M ^ b * N + b * g * N ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hp : M ^ b ≤ N ^ b := Nat.pow_le_pow_left (by omega) _
    calc
      N ^ (b + 1) * N = (N ^ b * N) * N := by rw [pow_succ]
      _ ≤ (M ^ b * N + b * g * N ^ b) * N := Nat.mul_le_mul_right _ ih
      _ = (M ^ (b + 1) * N + b * g * N ^ (b + 1)) + M ^ b * (g * N) := by
        rw [pow_succ M b, pow_succ N b, ← h]
        ring
      _ ≤ (M ^ (b + 1) * N + b * g * N ^ (b + 1)) + N ^ b * (g * N) :=
        Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ hp)
      _ = M ^ (b + 1) * N + (b + 1) * g * N ^ (b + 1) := by
        rw [pow_succ N b]
        ring

/-- A good fraction of at least 1/b suffices for the half-sample test. -/
private theorem amplification (h : g + M = N) (b : ℕ) :
    M ^ b * (N + b * g) ≤ N ^ b * N := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      M ^ (b + 1) * (N + (b + 1) * g)
          ≤ M ^ (b + 1) * (N + (b + 1) * g) + M ^ b * (b + 1) * g ^ 2 :=
            Nat.le_add_right _ _
      _ = M ^ b * (N + b * g) * N := by
        rw [pow_succ M b, ← h]
        ring
      _ ≤ N ^ b * N * N := Nat.mul_le_mul_right _ ih
      _ = N ^ (b + 1) * N := by rw [pow_succ]

theorem lower_of_half (h : g + M = N) (b : ℕ) (hh : 2 * M ^ b ≤ N ^ b) :
    N ≤ 2 * b * g := by
  by_cases hn : N = 0
  · rw [hn]
    exact Nat.zero_le _
  have hu := union_bound h b
  have ht := Nat.mul_le_mul_right N hh
  rw [mul_assoc 2 (M ^ b) N] at ht
  have haux : N ^ b * N ≤ 2 * (b * g * N ^ b) := by omega
  have hpos : 0 < N ^ b := Nat.pow_pos (Nat.pos_of_ne_zero hn)
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    N * N ^ b = N ^ b * N := mul_comm _ _
    _ ≤ 2 * (b * g * N ^ b) := haux
    _ = 2 * b * g * N ^ b := by ring

theorem half_of_lower (h : g + M = N) (b : ℕ) (hn : 0 < N) (hl : N ≤ b * g) :
    2 * M ^ b ≤ N ^ b := by
  refine le_of_mul_le_mul_right ?_ hn
  calc
    2 * M ^ b * N = M ^ b * (N + N) := by ring
    _ ≤ M ^ b * (N + b * g) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl N) hl)
    _ ≤ N ^ b * N := amplification h b

/-- For N > 0 this is the least integer b whose square is at least N. -/
def rootSize (N : ℕ) : ℕ := Nat.sqrt (N - 1) + 1

theorem rootSize_spec (hn : 0 < N) :
    (rootSize N - 1) ^ 2 < N ∧ N ≤ rootSize N ^ 2 := by
  unfold rootSize
  have hlo := Nat.sqrt_le' (N - 1)
  have hhi := Nat.lt_succ_sqrt' (N - 1)
  rw [Nat.add_sub_cancel]
  change Nat.sqrt (N - 1) ^ 2 < N ∧ N ≤ (Nat.sqrt (N - 1)).succ ^ 2
  omega

theorem root_lower (hn : 0 < N) (h : N ≤ 2 * rootSize N * g) :
    rootSize N ≤ 2 * g + 1 := by
  have hlo := (rootSize_spec hn).1
  unfold rootSize at h hlo ⊢
  rw [Nat.add_sub_cancel] at hlo
  let t := Nat.sqrt (N - 1)
  change t ^ 2 < N at hlo
  change N ≤ 2 * (t + 1) * g at h
  change t + 1 ≤ 2 * g + 1
  by_contra hlarge
  have ht : 2 * g + 1 ≤ t := by omega
  have hk : 2 * (t + 1) * g + (t + 1) ≤ t * (t + 1) := by
    calc
      2 * (t + 1) * g + (t + 1) = (2 * g + 1) * (t + 1) := by ring
      _ ≤ t * (t + 1) := Nat.mul_le_mul_right _ ht
  have htr : t * (t + 1) = t ^ 2 + t := by ring
  rw [htr] at hk
  omega

end Secondgen.Admission.Nonfull
