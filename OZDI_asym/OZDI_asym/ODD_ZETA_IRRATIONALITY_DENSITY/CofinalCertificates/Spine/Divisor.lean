import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.main
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat

/-! Finite Möbius cancellation at the endpoint of a positive integer interval. -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Finset

def muQ (n : ℕ) : ℚ := (ArithmeticFunction.moebius n : ℚ)

@[simp] theorem muQ_one : muQ 1 = 1 := by
  rw [muQ, ArithmeticFunction.moebius_apply_one, Int.cast_one]

theorem muQ_sq_le (n : ℕ) : muQ n ^ 2 ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> norm_num [muQ, h]

theorem muQ_divisors (m : ℕ) :
    (∑ n ∈ m.divisors, muQ n) = if m = 1 then 1 else 0 := by
  change (∑ n ∈ m.divisors, (ArithmeticFunction.moebius : ArithmeticFunction ℚ) n) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

private theorem count_multiples (m n : ℕ) (hn : 0 < n) :
    ((Icc 1 m).filter fun j => n ∣ j).card = m / n := by
  have he : ((Icc 1 m).filter fun j => n ∣ j) =
      (Icc 1 (m / n)).image (fun k => n * k) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hj, hle⟩, ⟨k, rfl⟩⟩
      have hk : 1 ≤ k := by
        by_contra h
        have hk0 : k = 0 := by omega
        simp [hk0] at hj
      refine ⟨k, ⟨hk, (Nat.le_div_iff_mul_le hn).2 ?_⟩, rfl⟩
      rw [Nat.mul_comm]
      exact hle
    · rintro ⟨k, ⟨hk, hle⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hn hk, ?_⟩, ⟨k, rfl⟩⟩
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hn).1 hle
  have hi : Function.Injective (fun k : ℕ => n * k) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hn hab
  simp only [he, card_image_of_injective _ hi, Nat.card_Icc, Nat.add_sub_cancel]

/-- Counting multiples first and then summing over divisors gives the same
finite triangular sum. Only the divisor sum at one survives. -/
theorem floor_sum (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Icc 1 m, muQ n * ((m / n : ℕ) : ℚ)) = 1 := by
  calc
    _ = ∑ n ∈ Icc 1 m, ∑ j ∈ Icc 1 m, if n ∣ j then muQ n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter (fun j : ℕ => n ∣ j) (fun _ => muQ n), sum_const,
        count_multiples m n (mem_Icc.mp hn).1,
        nsmul_eq_mul, mul_comm]
    _ = ∑ j ∈ Icc 1 m, ∑ n ∈ j.divisors, muQ n := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hj0 : 0 < j := (mem_Icc.mp hj).1
      have he : ((Icc 1 m).filter fun n => n ∣ j) = j.divisors := by
        ext n
        rw [mem_filter]
        constructor
        · exact fun h => Nat.mem_divisors.mpr ⟨h.2, hj0.ne'⟩
        · intro h
          exact ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
            (Nat.divisor_le h).trans (mem_Icc.mp hj).2⟩, Nat.dvd_of_mem_divisors h⟩
      rw [← sum_filter (fun n : ℕ => n ∣ j) muQ, he]
    _ = 1 := by
      rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hm⟩)]
      · simp [muQ_divisors]
      · intro j _ hj
        rw [muQ_divisors, if_neg hj]

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
