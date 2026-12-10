import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumExactCollision_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellExactMixingDini_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Maximum exact pair-sum fibre cardinality on one canonical fourth-wavelet shell.
-/
noncomputable def upperFourthCollisionMultiplicity
    (Y shell : ℕ) : ℕ :=
  Finset.univ.sup
    (fun P : UpperFourthPair Y shell =>
      (upperFourthPairCollisionFiber Y shell P).card)

/-- Every collision fibre is bounded by the maximum multiplicity. -/
theorem upperFourthPairCollisionFiber_card_le_multiplicity
    (Y shell : ℕ) (P : UpperFourthPair Y shell) :
    (upperFourthPairCollisionFiber Y shell P).card ≤
      upperFourthCollisionMultiplicity Y shell := by
  classical
  unfold upperFourthCollisionMultiplicity
  exact Finset.le_sup (s := (Finset.univ : Finset (UpperFourthPair Y shell))) P
    (by simp)

/--
Elementary symmetric product inequality used in the collision-energy estimate.
-/
theorem mul_le_half_sq_add_sq (a b : ℝ) :
    a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

/--
Exact collision energy is bounded by maximum pair-sum multiplicity times the
pair coefficient square mass.

This is strictly weaker than pair-sum rigidity: no class is required to have
size at most two.
-/
theorem upperFourthExactPairCollisionEnergy_le_multiplicity_mul
    (Y shell : ℕ) :
    upperFourthExactPairCollisionEnergy Y shell ≤
      (upperFourthCollisionMultiplicity Y shell : ℝ) *
        (upperFourthPairCoefficientSquareMass Y shell) ^ 2 := by
  classical
  unfold upperFourthExactPairCollisionEnergy
  have hrow :
      ∀ P : UpperFourthPair Y shell,
        (∑ Q : UpperFourthPair Y shell,
          if upperFourthPairFrequency Y shell P =
              upperFourthPairFrequency Y shell Q then
            upperFourthPairWeight Y shell P *
              upperFourthPairWeight Y shell Q
          else 0)
        ≤
        ((upperFourthCollisionMultiplicity Y shell : ℝ) *
            (upperFourthPairWeight Y shell P) ^ 2 +
          ∑ Q in upperFourthPairCollisionFiber Y shell P,
            (upperFourthPairWeight Y shell Q) ^ 2) / 2 := by
    intro P
    rw [show
      (∑ Q : UpperFourthPair Y shell,
        if upperFourthPairFrequency Y shell P =
            upperFourthPairFrequency Y shell Q then
          upperFourthPairWeight Y shell P *
            upperFourthPairWeight Y shell Q
        else 0)
      =
      ∑ Q in upperFourthPairCollisionFiber Y shell P,
        upperFourthPairWeight Y shell P *
          upperFourthPairWeight Y shell Q by
        unfold upperFourthPairCollisionFiber
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro Q _
        by_cases h :
            upperFourthPairFrequency Y shell Q =
              upperFourthPairFrequency Y shell P
        · simp [h, h.symm]
        · simp [h, Ne.symm h]]
    calc
      (∑ Q in upperFourthPairCollisionFiber Y shell P,
          upperFourthPairWeight Y shell P *
            upperFourthPairWeight Y shell Q)
        ≤
      ∑ Q in upperFourthPairCollisionFiber Y shell P,
        ((upperFourthPairWeight Y shell P) ^ 2 +
          (upperFourthPairWeight Y shell Q) ^ 2) / 2 := by
            apply Finset.sum_le_sum
            intro Q _
            exact mul_le_half_sq_add_sq _ _
      _ =
        (((upperFourthPairCollisionFiber Y shell P).card : ℝ) *
            (upperFourthPairWeight Y shell P) ^ 2 +
          ∑ Q in upperFourthPairCollisionFiber Y shell P,
            (upperFourthPairWeight Y shell Q) ^ 2) / 2 := by
          rw [Finset.sum_div]
          congr 1
          rw [Finset.sum_add_distrib, Finset.sum_const_nat]
          simp [nsmul_eq_mul]
      _ ≤
        ((upperFourthCollisionMultiplicity Y shell : ℝ) *
            (upperFourthPairWeight Y shell P) ^ 2 +
          ∑ Q in upperFourthPairCollisionFiber Y shell P,
            (upperFourthPairWeight Y shell Q) ^ 2) / 2 := by
          gcongr
          exact_mod_cast
            upperFourthPairCollisionFiber_card_le_multiplicity Y shell P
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
      (((upperFourthCollisionMultiplicity Y shell : ℝ) *
          (upperFourthPairWeight Y shell P) ^ 2 +
        ∑ Q in upperFourthPairCollisionFiber Y shell P,
          (upperFourthPairWeight Y shell Q) ^ 2) / 2) := by
            exact Finset.sum_le_sum fun P _ => hrow P
    _ ≤
      (upperFourthCollisionMultiplicity Y shell : ℝ) *
        ∑ P : UpperFourthPair Y shell,
          (upperFourthPairWeight Y shell P) ^ 2 := by
      have hsecond :
          (∑ P : UpperFourthPair Y shell,
            ∑ Q in upperFourthPairCollisionFiber Y shell P,
              (upperFourthPairWeight Y shell Q) ^ 2)
          ≤
          (upperFourthCollisionMultiplicity Y shell : ℝ) *
            ∑ Q : UpperFourthPair Y shell,
              (upperFourthPairWeight Y shell Q) ^ 2 := by
        -- Symmetry of pair-frequency equality gives the same multiplicity
        -- bound in columns as in rows.
        calc
          _ =
            ∑ Q : UpperFourthPair Y shell,
              ∑ P in upperFourthPairCollisionFiber Y shell Q,
                (upperFourthPairWeight Y shell Q) ^ 2 := by
              -- finite Fubini with the symmetric collision predicate
              simp_rw [upperFourthPairCollisionFiber]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro Q
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro P _
              by_cases h :
                  upperFourthPairFrequency Y shell P =
                    upperFourthPairFrequency Y shell Q
              · simp [h, h.symm]
              · simp [h, Ne.symm h]
          _ ≤
            ∑ Q : UpperFourthPair Y shell,
              (upperFourthCollisionMultiplicity Y shell : ℝ) *
                (upperFourthPairWeight Y shell Q) ^ 2 := by
              apply Finset.sum_le_sum
              intro Q _
              rw [Finset.sum_const_nat]
              simp [nsmul_eq_mul]
              gcongr
              exact_mod_cast
                upperFourthPairCollisionFiber_card_le_multiplicity Y shell Q
          _ = _ := by rw [Finset.mul_sum]
      rw [Finset.sum_div, Finset.sum_add_distrib]
      have hfirst :
          ∑ P : UpperFourthPair Y shell,
              (upperFourthCollisionMultiplicity Y shell : ℝ) *
                (upperFourthPairWeight Y shell P) ^ 2
            =
          (upperFourthCollisionMultiplicity Y shell : ℝ) *
            ∑ P : UpperFourthPair Y shell,
              (upperFourthPairWeight Y shell P) ^ 2 := by
        rw [Finset.mul_sum]
      rw [hfirst]
      linarith
    _ =
      (upperFourthCollisionMultiplicity Y shell : ℝ) *
        (upperFourthPairCoefficientSquareMass Y shell) ^ 2 := by
      unfold upperFourthPairWeight upperFourthPairCoefficientSquareMass
      rw [← Fintype.sum_prod_type, Fintype.sum_mul_sum]
      simp_rw [mul_pow]
      ring

/--
A quantitative structured collision donor weaker than Sidon rigidity.

Any fixed positive power saving over the trivial linear-in-height collision
multiplicity is sufficient after the classical square-mass estimate.
-/
def CriticalHighShellCollisionMultiplicityPowerSaving : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      (upperFourthCollisionMultiplicity Y shell : ℝ) ≤
        C * Real.rpow (1 + upperShellHeight Y shell) (1 - δ)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
