import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumRigidity_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

def upperFourthPairSwap
    {Y shell : ℕ} (P : UpperFourthPair Y shell) :
    UpperFourthPair Y shell :=
  (P.2, P.1)

theorem upperFourthPairWeight_swap
    {Y shell : ℕ} (P : UpperFourthPair Y shell) :
    upperFourthPairWeight Y shell (upperFourthPairSwap P) =
      upperFourthPairWeight Y shell P := by
  unfold upperFourthPairWeight upperFourthPairSwap
  ring

theorem pairFrequency_eq_imp_eq_or_swap
    {Y shell : ℕ}
    (hRig : (upperFourthWaveletPacket Y shell).PairSumRigid)
    (P Q : UpperFourthPair Y shell)
    (hfreq : upperFourthPairFrequency Y shell P =
      upperFourthPairFrequency Y shell Q) :
    Q = P ∨ Q = upperFourthPairSwap P := by
  unfold upperFourthPairFrequency at hfreq
  have h := hRig P.1 P.2 Q.1 Q.2 hfreq
  rcases h with h | h
  · left
    apply Prod.ext
    · exact h.1.symm
    · exact h.2.symm
  · right
    apply Prod.ext
    · exact h.2.symm
    · exact h.1.symm

def upperFourthPairCollisionFiber
    (Y shell : ℕ) (P : UpperFourthPair Y shell) :
    Finset (UpperFourthPair Y shell) :=
  Finset.univ.filter fun Q =>
    upperFourthPairFrequency Y shell Q =
      upperFourthPairFrequency Y shell P

theorem upperFourthPairCollisionFiber_card_le_two
    {Y shell : ℕ}
    (hRig : (upperFourthWaveletPacket Y shell).PairSumRigid)
    (P : UpperFourthPair Y shell) :
    (upperFourthPairCollisionFiber Y shell P).card ≤ 2 := by
  classical
  have hsub :
      upperFourthPairCollisionFiber Y shell P ⊆
        ({P, upperFourthPairSwap P} : Finset (UpperFourthPair Y shell)) := by
    intro Q hQ
    simp only [upperFourthPairCollisionFiber, Finset.mem_filter,
      Finset.mem_univ, true_and] at hQ
    have hm := pairFrequency_eq_imp_eq_or_swap hRig P Q hQ.symm
    rcases hm with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans (by simp)

theorem upperFourthPairWeight_mul_eq_sq_of_collision
    {Y shell : ℕ}
    (hRig : (upperFourthWaveletPacket Y shell).PairSumRigid)
    (P Q : UpperFourthPair Y shell)
    (hfreq : upperFourthPairFrequency Y shell Q =
      upperFourthPairFrequency Y shell P) :
    upperFourthPairWeight Y shell P * upperFourthPairWeight Y shell Q =
      (upperFourthPairWeight Y shell P) ^ 2 := by
  have hm := pairFrequency_eq_imp_eq_or_swap hRig P Q hfreq.symm
  rcases hm with rfl | rfl
  · ring
  · rw [upperFourthPairWeight_swap]
    ring

theorem upperFourthPairCollisionFiber_sum_le_two_sq
    {Y shell : ℕ}
    (hRig : (upperFourthWaveletPacket Y shell).PairSumRigid)
    (P : UpperFourthPair Y shell) :
    (∑ Q in upperFourthPairCollisionFiber Y shell P,
      upperFourthPairWeight Y shell P * upperFourthPairWeight Y shell Q)
      ≤ 2 * (upperFourthPairWeight Y shell P) ^ 2 := by
  classical
  have hconst :
      (∑ Q in upperFourthPairCollisionFiber Y shell P,
        upperFourthPairWeight Y shell P * upperFourthPairWeight Y shell Q)
        =
      (upperFourthPairCollisionFiber Y shell P).card *
        (upperFourthPairWeight Y shell P) ^ 2 := by
    calc
      _ = ∑ _Q in upperFourthPairCollisionFiber Y shell P,
          (upperFourthPairWeight Y shell P) ^ 2 := by
            apply Finset.sum_congr rfl
            intro Q hQ
            simp only [upperFourthPairCollisionFiber, Finset.mem_filter,
              Finset.mem_univ, true_and] at hQ
            exact upperFourthPairWeight_mul_eq_sq_of_collision hRig P Q hQ
      _ = _ := by
        rw [Finset.sum_const_nat]
        simp [nsmul_eq_mul]
  rw [hconst]
  have hcard := upperFourthPairCollisionFiber_card_le_two hRig P
  have hsq : 0 ≤ (upperFourthPairWeight Y shell P) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast hcard :
      ((upperFourthPairCollisionFiber Y shell P).card : ℝ) ≤ 2) hsq

theorem pairSumRigidExactCollisionBound :
    PairSumRigidExactCollisionBound := by
  intro Y shell hRig
  unfold upperFourthExactPairCollisionEnergy upperFourthPairSumWickUpper
  have hsum :
      (∑ P : UpperFourthPair Y shell,
        ∑ Q : UpperFourthPair Y shell,
          if upperFourthPairFrequency Y shell P =
              upperFourthPairFrequency Y shell Q then
            upperFourthPairWeight Y shell P *
              upperFourthPairWeight Y shell Q
          else 0)
      ≤
      ∑ P : UpperFourthPair Y shell,
        2 * (upperFourthPairWeight Y shell P) ^ 2 := by
    apply Finset.sum_le_sum
    intro P _
    rw [show
      (∑ Q : UpperFourthPair Y shell,
        if upperFourthPairFrequency Y shell P =
            upperFourthPairFrequency Y shell Q then
          upperFourthPairWeight Y shell P * upperFourthPairWeight Y shell Q
        else 0)
      =
      ∑ Q in upperFourthPairCollisionFiber Y shell P,
        upperFourthPairWeight Y shell P * upperFourthPairWeight Y shell Q by
        classical
        unfold upperFourthPairCollisionFiber
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro Q _
        by_cases h : upperFourthPairFrequency Y shell Q =
            upperFourthPairFrequency Y shell P
        · simp [h, h.symm]
        · simp [h, Ne.symm h]]
    exact upperFourthPairCollisionFiber_sum_le_two_sq hRig P
  calc
    _ ≤ ∑ P : UpperFourthPair Y shell,
        2 * (upperFourthPairWeight Y shell P) ^ 2 := hsum
    _ = 2 * (upperFourthPairCoefficientSquareMass Y shell) ^ 2 := by
      unfold upperFourthPairWeight upperFourthPairCoefficientSquareMass
      rw [Finset.mul_sum]
      simp_rw [mul_pow]
      rw [← Fintype.sum_prod_type, Fintype.sum_mul_sum]
      ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
