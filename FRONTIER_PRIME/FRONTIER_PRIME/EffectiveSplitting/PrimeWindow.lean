import FRONTIER_PRIME.Spine.Chebotarev

/-!
# Reindexing split progressions by rational primes

The map t ↦ m*t+1 takes the half-open trial interval to the same
endpoint convention on the prime side. The exponent is recovered by
exact division, and the extra divisibility test selects the progression.
-/

namespace FrontierPrime.ES

open PrimeSeedAdmissibility
open scoped Classical
set_option autoImplicit false

def primeWindow (X m : ℕ) : Finset ℕ :=
  Finset.Ioc (m * X + 1) (m * (2 * X) + 1)

def exponentTest (m n q : ℕ) : Prop :=
  Nat.Prime q ∧ m * n ∣ q - 1 ∧ q ∣ mersenne ((q - 1) / m)

private theorem mem_window_iff (X m n t : ℕ) (hm : 0 < m) :
    t ∈ (splitRange X m).filter (fun t => n ∣ t) ↔
      m * t + 1 ∈ (primeWindow X m).filter (exponentTest m n) := by
  have hlo : m * X + 1 < m * t + 1 ↔ X < t :=
    (show m * X + 1 < m * t + 1 ↔ m * X < m * t by omega).trans
      (mul_lt_mul_iff_right₀ hm)
  have hhi : m * t + 1 ≤ m * (2 * X) + 1 ↔ t ≤ 2 * X :=
    (show m * t + 1 ≤ m * (2 * X) + 1 ↔ m * t ≤ m * (2 * X) by omega).trans
      (mul_le_mul_iff_right₀ hm)
  have hd : m * n ∣ m * t ↔ n ∣ t := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, mul_left_cancel₀ hm.ne' (hk.trans (Nat.mul_assoc m n k))⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (Nat.mul_assoc m n k).symm⟩
  simp only [splitRange, primeWindow, Finset.mem_filter, Finset.mem_Ioc, exponentTest,
    hlo, hhi, Nat.add_sub_cancel, hd, Nat.mul_div_cancel_left t hm]
  tauto

/-- Every progression term corresponds to exactly one prime in the window. -/
theorem progression_window (X m n : ℕ) (hX : 1 ≤ X) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    progressionCount X m n =
      (((primeWindow X m).filter (exponentTest m n)).card : ℝ) := by
  clear hX hn
  have hm0 : 0 < m := by omega
  have hc : ((splitRange X m).filter (fun t => n ∣ t)).card =
      ((primeWindow X m).filter (exponentTest m n)).card := by
    refine Finset.card_bij (fun t _ => m * t + 1) ?_ ?_ ?_
    · intro t ht
      exact (mem_window_iff X m n t hm0).mp ht
    · intro t _ u _ he
      exact mul_left_cancel₀ hm0.ne' (Nat.add_right_cancel he)
    · intro q hq
      have htest : exponentTest m n q := (Finset.mem_filter.mp hq).2
      obtain ⟨k, hk⟩ := htest.2.1
      have hq1 : 1 ≤ q := (by decide : 1 ≤ 2).trans htest.1.two_le
      have he : m * (n * k) + 1 = q := by
        rw [← Nat.mul_assoc, ← hk, Nat.sub_add_cancel hq1]
      refine ⟨n * k, ?_, he⟩
      rw [mem_window_iff X m n (n * k) hm0, he]
      exact hq
  unfold progressionCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hc]

end FrontierPrime.ES
