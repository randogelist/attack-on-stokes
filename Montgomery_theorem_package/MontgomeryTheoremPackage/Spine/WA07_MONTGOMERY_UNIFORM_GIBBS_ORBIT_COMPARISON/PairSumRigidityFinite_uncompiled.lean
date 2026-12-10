import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumRigidity_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Swap the two coordinates of an ordered upper-fourth pair. -/
def upperFourthPairSwap
    {Y shell : ℕ} (P : UpperFourthPair Y shell) :
    UpperFourthPair Y shell :=
  (P.2, P.1)

@[simp] theorem upperFourthPairFrequency_swap
    (Y shell : ℕ) (P : UpperFourthPair Y shell) :
    upperFourthPairFrequency Y shell (upperFourthPairSwap P) =
      upperFourthPairFrequency Y shell P := by
  unfold upperFourthPairFrequency upperFourthPairSwap
  ring

@[simp] theorem upperFourthPairWeight_swap
    (Y shell : ℕ) (P : UpperFourthPair Y shell) :
    upperFourthPairWeight Y shell (upperFourthPairSwap P) =
      upperFourthPairWeight Y shell P := by
  unfold upperFourthPairWeight upperFourthPairSwap
  ring

/-- Under pair-sum rigidity an exact collision is either identity or swap. -/
theorem pairSumRigid_collision_eq_or_swap
    {Y shell : ℕ}
    (hRig : (upperFourthWaveletPacket Y shell).PairSumRigid)
    (P Q : UpperFourthPair Y shell)
    (hPQ :
      upperFourthPairFrequency Y shell P =
        upperFourthPairFrequency Y shell Q) :
    Q = P ∨ Q = upperFourthPairSwap P := by
  have h :=
    hRig P.1 P.2 Q.1 Q.2 hPQ
  rcases h with h | h
  · left
    apply Prod.ext
    · exact h.1.symm
    · exact h.2.symm
  · right
    apply Prod.ext
    · exact h.2.symm
    · exact h.1.symm

/-- Collision finset for one ordered pair. -/
def upperFourthCollisionSet
    (Y shell : ℕ) (P : UpperFourthPair Y shell) :
    Finset (UpperFourthPair Y shell) :=
  Finset.univ.filter fun Q =>
    upperFourthPairFrequency Y shell P =
      upperFourthPairFrequency Y shell Q

/-- Under rigidity the collision finset is exactly P and its swap. -/
theorem upperFourthCollisionSet_eq_pair
    {Y shell : ℕ}
    (hRig : (upperFourthWaveletPacket Y shell).PairSumRigid)
    (P : UpperFourthPair Y shell) :
    upperFourthCollisionSet Y shell P =
      {P, upperFourthPairSwap P} := by
  classical
  ext Q
  simp only [upperFourthCollisionSet, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    exact pairSumRigid_collision_eq_or_swap hRig P Q h
  · intro h
    rcases h with rfl | rfl
    · rfl
    · exact (upperFourthPairFrequency_swap Y shell P).symm

/-- One collision fiber contributes at most twice its pair-weight square. -/
theorem upperFourth_collisionFiber_le_two_sq
    {Y shell : ℕ}
    (hRig : (upperFourthWaveletPacket Y shell).PairSumRigid)
    (P : UpperFourthPair Y shell) :
    (∑ Q : UpperFourthPair Y shell,
      if upperFourthPairFrequency Y shell P =
          upperFourthPairFrequency Y shell Q then
        upperFourthPairWeight Y shell P *
          upperFourthPairWeight Y shell Q
      else 0)
      ≤
    2 * (upperFourthPairWeight Y shell P) ^ 2 := by
  classical
  have hfilter :
      (∑ Q : UpperFourthPair Y shell,
        if upperFourthPairFrequency Y shell P =
            upperFourthPairFrequency Y shell Q then
          upperFourthPairWeight Y shell P *
            upperFourthPairWeight Y shell Q
        else 0)
        =
      ∑ Q in upperFourthCollisionSet Y shell P,
        upperFourthPairWeight Y shell P *
          upperFourthPairWeight Y shell Q := by
    simp [upperFourthCollisionSet, Finset.sum_filter]
  rw [hfilter, upperFourthCollisionSet_eq_pair hRig P]
  by_cases hs : P = upperFourthPairSwap P
  · have hs' : upperFourthPairSwap P = P := hs.symm
    simp [hs, hs', upperFourthPairWeight_swap]
    nlinarith [sq_nonneg (upperFourthPairWeight Y shell P)]
  · rw [Finset.sum_pair hs]
    rw [upperFourthPairWeight_swap]
    ring_nf
    nlinarith [sq_nonneg (upperFourthPairWeight Y shell P)]

/-- Sum of ordered-pair weight squares is the square of coefficient-square mass. -/
theorem upperFourth_sum_pairWeight_sq
    (Y shell : ℕ) :
    (∑ P : UpperFourthPair Y shell,
      (upperFourthPairWeight Y shell P) ^ 2)
      =
    (upperFourthPairCoefficientSquareMass Y shell) ^ 2 := by
  unfold upperFourthPairWeight
    upperFourthPairCoefficientSquareMass
  rw [show
      (∑ P :
          Fin (upperFourthWaveletPacket Y shell).n ×
            Fin (upperFourthWaveletPacket Y shell).n,
        (upperFourthComplexCoefficient Y shell P.1 *
          upperFourthComplexCoefficient Y shell P.2) ^ 2)
        =
      ∑ i : Fin (upperFourthWaveletPacket Y shell).n,
        ∑ j : Fin (upperFourthWaveletPacket Y shell).n,
          (upperFourthComplexCoefficient Y shell i *
            upperFourthComplexCoefficient Y shell j) ^ 2 by
          exact Fintype.sum_prod_type _]
  simp only [mul_pow]
  rw [← Fintype.sum_mul_sum]
  ring

/-- Exact pair-sum rigidity supplies the safe complex Wick collision bound. -/
theorem pairSumRigidExactCollisionBound :
    PairSumRigidExactCollisionBound := by
  intro Y shell hRig
  unfold upperFourthExactPairCollisionEnergy
    upperFourthPairSumWickUpper
  calc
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
        exact Finset.sum_le_sum fun P _ =>
          upperFourth_collisionFiber_le_two_sq hRig P
    _ =
      2 * ∑ P : UpperFourthPair Y shell,
        (upperFourthPairWeight Y shell P) ^ 2 := by
          rw [Finset.mul_sum]
    _ =
      2 * (upperFourthPairCoefficientSquareMass Y shell) ^ 2 := by
        rw [upperFourth_sum_pairWeight_sq]

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
