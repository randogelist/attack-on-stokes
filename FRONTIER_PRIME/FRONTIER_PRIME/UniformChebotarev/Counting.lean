import FRONTIER_PRIME.UniformChebotarev.Abel
import FRONTIER_PRIME.UniformChebotarev.LogIntegral

/-! Remove the logarithmic weights from the split-prime count.
The partial sums start at two, so their constant term is t - 1. -/

set_option autoImplicit false

namespace FrontierPrime.UC

private theorem log_pos_of_two {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (q : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < q from hq))

private theorem weighted_count (m n v : ℕ) :
    (∑ q ∈ Finset.Icc 2 v, splitPrimeMass m n q * (Real.log (q : ℝ))⁻¹) =
      (ES.degreeK m n : ℝ) * ES.windowCount ES.fullySplit m n 1 v := by
  classical
  have hI : Finset.Ioc 1 v = Finset.Icc 2 v := by
    ext q
    simp only [Finset.mem_Ioc, Finset.mem_Icc] <;> omega
  unfold ES.windowCount
  rw [hI]
  calc
    _ = ∑ q ∈ Finset.Icc 2 v, if ES.fullySplit m n q then (ES.degreeK m n : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hlog := log_pos_of_two (Finset.mem_Icc.mp hq).1
      by_cases h : ES.fullySplit m n q
      · simp only [splitPrimeMass, if_pos h, mul_assoc, mul_inv_cancel₀ hlog.ne', mul_one]
      · simp [splitPrimeMass, h]
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem count_of_theta {m n v : ℕ} (hv : 2 ≤ v) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ t : ℕ, 2 ≤ t → t ≤ v → |theta m n t - (t : ℝ)| ≤ B) :
    |(ES.degreeK m n : ℝ) * ES.windowCount ES.fullySplit m n 1 v - ES.liPart 2 v| ≤
      (B + 2) * (Real.log 2)⁻¹ := by
  have ha (t : ℕ) (ht2 : 2 ≤ t) (htv : t ≤ v) :
      |∑ q ∈ Finset.Icc 2 t, (splitPrimeMass m n q - 1)| ≤ B + 1 := by
    have hcard : ((Finset.Icc 2 t).card : ℝ) = (t : ℝ) - 1 := by
      have he : (Finset.Icc 2 t).card = t - 1 := by rw [Nat.card_Icc] <;> omega
      rw [he, Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_one]
    have he : (∑ q ∈ Finset.Icc 2 t, (splitPrimeMass m n q - 1)) =
        (theta m n t - (t : ℝ)) + 1 := by
      unfold theta
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (ht t ht2 htv) (by norm_num))
  have hanti (q : ℕ) (hq : 2 ≤ q) :
      (Real.log ((q + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (q : ℝ))⁻¹ := by
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    simpa only [one_div] using one_div_le_one_div_of_le (log_pos_of_two hq)
      (Real.log_le_log hq0 (Nat.cast_le.mpr (Nat.le_succ q)))
  have hab := abel_bound (fun q => splitPrimeMass m n q - 1)
    (fun q => (Real.log (q : ℝ))⁻¹) hv (add_nonneg hB zero_le_one) ha
    (fun _ hq => inv_nonneg.mpr (log_pos_of_two hq).le) hanti
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, weighted_count, Nat.cast_two] at hab
  let S := ∑ q ∈ Finset.Icc 2 v, (Real.log (q : ℝ))⁻¹
  let N := (ES.degreeK m n : ℝ) * ES.windowCount ES.fullySplit m n 1 v
  calc
    |N - ES.liPart 2 v| = |(N - S) + (S - ES.liPart 2 v)| := by rw [sub_add_sub_cancel]
    _ ≤ |N - S| + |S - ES.liPart 2 v| := abs_add_le _ _
    _ ≤ (B + 1) * (Real.log 2)⁻¹ + (Real.log 2)⁻¹ := add_le_add hab (sum_invlog_li hv)
    _ = _ := by ring

end FrontierPrime.UC
