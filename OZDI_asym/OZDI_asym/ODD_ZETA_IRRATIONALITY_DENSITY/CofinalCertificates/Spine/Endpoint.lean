import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Coordinates

/-! The correction at the last site cancels the reciprocal mass and preserves
the exact Möbius floor identity at every earlier positive site. -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Finset

def mass (N : ℕ) : ℚ :=
  (N : ℚ) * ∑ n ∈ Icc 1 (N - 1), muQ n / (n : ℚ)

theorem mass_eq {N : ℕ} (hN : 2 ≤ N) :
    mass N = 1 + ∑ n ∈ Icc 1 (N - 1), muQ n * b N n := by
  have he : (∑ n ∈ Icc 1 (N - 1), muQ n * ((N : ℚ) / (n : ℚ))) = mass N := by
    rw [mass, Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  simp only [b, mul_sub, sum_sub_distrib, he, floor_sum (N - 1) (by omega)]
  ring

theorem mass_div {N : ℕ} (hN : 0 < N) :
    mass N / (N : ℚ) = ∑ n ∈ Icc 1 (N - 1), muQ n / (n : ℚ) := by
  have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [div_eq_iff hn, mass, mul_comm]

theorem mass_cancel {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Icc 1 (N - 1), muQ n / (n : ℚ)) - mass N / (N : ℚ) = 0 := by
  rw [mass_div hN, sub_self]

/-- Value of the corrected floor residual at a positive integer site. -/
def floorResidual (N m : ℕ) : ℚ :=
  1 - (∑ n ∈ Icc 1 (N - 1), muQ n * ((m / n : ℕ) : ℚ)) +
    mass N * ((m / N : ℕ) : ℚ)

theorem floorResidual_zero {N m : ℕ} (hm : 1 ≤ m) (hmN : m < N) :
    floorResidual N m = 0 := by
  have hs : (∑ n ∈ Icc 1 (N - 1), muQ n * ((m / n : ℕ) : ℚ)) = 1 := by
    rw [← floor_sum m hm]
    symm
    apply Finset.sum_subset
    · intro n hn
      obtain ⟨hl, hu⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨hl, by omega⟩
    · intro n hn hn'
      have hl := (mem_Icc.mp hn).1
      have hmn : m < n := lt_of_not_ge (fun h => hn' (mem_Icc.mpr ⟨hl, h⟩))
      rw [Nat.div_eq_of_lt hmn, Nat.cast_zero, mul_zero]
  rw [floorResidual, hs, Nat.div_eq_of_lt hmN, Nat.cast_zero, mul_zero, sub_self, add_zero]

def meanValue (N m : ℕ) : ℚ := ∑ i ∈ Finset.range N, coord N i m

theorem meanValue_eq {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    meanValue N m = 1 - 1 / (m : ℚ) +
      (∑ n ∈ Icc 1 (N - 1), muQ n * psi n m) - mass N * psi N m := by
  have hi : Finset.range N = insert 0 (Icc 1 (N - 1)) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hc : (∑ i ∈ Icc 1 (N - 1), coord N i m) =
      ∑ i ∈ Icc 1 (N - 1), (muQ i * psi i m - muQ i * b N i * psi N m) := by
    refine sum_congr rfl fun i hi' => ?_
    have hp : 0 < i := (mem_Icc.mp hi').1
    rw [coord, if_neg hp.ne', mul_sub, ← mul_assoc]
  rw [meanValue, hi, sum_insert (by simp : (0 : ℕ) ∉ Icc 1 (N - 1)),
    hc, sum_sub_distrib, ← Finset.sum_mul, coord, if_pos rfl, mass_eq hN]
  ring

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
