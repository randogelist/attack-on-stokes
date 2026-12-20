import FRONTIER_PRIME.UniformChebotarev.SmallPrimes
import FRONTIER_PRIME.UniformChebotarev.LocalMass

/-! Only primes up to the larger of the two exponents and the square
root of the height contribute to the difference between ψ and θ. -/

set_option autoImplicit false

namespace FrontierPrime.UC

theorem psi_theta_gap {m n v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hc : Nat.Coprime n m)
    (hv : 2 ≤ v) :
    |psi m n v - theta m n v| ≤
      2 * (ES.degreeK m n : ℝ) * Real.sqrt (v : ℝ) *
        ((ES.degreeK m n : ℝ) * Real.log (v : ℝ)) := by
  let B := max (max m n) (Nat.sqrt v)
  let P := (Finset.Icc 2 v).filter Nat.Prime
  let S := P.filter (fun q => q ≤ B)
  let C := (ES.degreeK m n : ℝ) * Real.log (v : ℝ)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ v by omega)))
  have hθ : theta m n v = ∑ q ∈ P, splitPrimeMass m n q := by
    unfold theta
    symm
    apply Finset.sum_subset (Finset.filter_subset Nat.Prime (Finset.Icc 2 v))
    intro q hq hnot
    have hns : ¬ ES.fullySplit m n q := fun hs =>
      hnot (Finset.mem_filter.mpr ⟨hq, hs.1⟩)
    simp [splitPrimeMass, hns]
  have hsum : psi m n v - theta m n v =
      ∑ q ∈ S, (localMass m n v q - splitPrimeMass m n q) := by
    rw [hθ]
    change (∑ q ∈ P, localMass m n v q) - (∑ q ∈ P, splitPrimeMass m n q) = _
    rw [← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.filter_subset (fun q => q ≤ B) P)
    intro q hq hnot
    have hlarge : B < q := lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hq, h⟩)
    obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hq
    exact sub_eq_zero.mpr (mass_exact hm hn hp (Finset.mem_Icc.mp hI).2 hlarge)
  have hcard : S.card ≤ min v B := by
    have hsub : S ⊆ Finset.Ioc 0 (min v B) := by
      intro q hq
      obtain ⟨hP, hB⟩ := Finset.mem_filter.mp hq
      obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hP
      exact Finset.mem_Ioc.mpr ⟨hp.pos, le_min (Finset.mem_Icc.mp hI).2 hB⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card hsub
  have hsize : (S.card : ℝ) ≤ 2 * (ES.degreeK m n : ℝ) * Real.sqrt (v : ℝ) :=
    (Nat.cast_le.mpr hcard).trans (cutoff_le hm hn hc hv)
  rw [hsum]
  calc
    _ ≤ ∑ q ∈ S, |localMass m n v q - splitPrimeMass m n q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ S, C := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hI, hp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
      exact mass_gap hm hn hp (Finset.mem_Icc.mp hI).2
    _ = (S.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize hC

end FrontierPrime.UC
