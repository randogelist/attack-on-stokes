import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Threshold
import Mathlib.Tactic.Ring

/-!
# A two-term trial for the Hardy defect

The polynomial is (4 + z) / 5. We retain the exact constant and linear
terms of the residual and bound its two shifted tails separately.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

private def fourTrial (i : Fin 2) : ℝ := if i = 0 then 4 / 5 else 1 / 5

private theorem fourTrial_zero : ‖trialCoeff fourTrial 0‖ ^ 2 = 1 / 25 := by
  have h : trialCoeff fourTrial 0 = ((1 - 4 / 5 : ℝ) : ℂ) := by
    simp [trialCoeff, Fin.sum_univ_two, fourTrial, shiftCoeff, baseCoeff_zero]
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num

private theorem fourTrial_succ (n : ℕ) :
    trialCoeff fourTrial (n + 1) =
      -(((4 / 5 : ℝ) : ℂ) * baseCoeff (n + 1) + ((1 / 5 : ℝ) : ℂ) * baseCoeff n) := by
  have hn : 1 ≤ n + 1 := Nat.succ_pos n
  simp [trialCoeff, Fin.sum_univ_two, fourTrial, shiftCoeff, hn]

private theorem fourTrial_one (g : ℝ) (hg : baseCoeff 1 = ((g - 1 : ℝ) : ℂ)) :
    ‖trialCoeff fourTrial 1‖ ^ 2 = ((4 / 5) * (1 - g) - 1 / 5) ^ 2 := by
  have h : trialCoeff fourTrial 1 = (((4 / 5) * (1 - g) - 1 / 5 : ℝ) : ℂ) := by
    rw [fourTrial_succ 0]
    simp only [Nat.zero_add, hg, baseCoeff_zero, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one]
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem fourTrial_succ_le (n : ℕ) :
    ‖trialCoeff fourTrial (n + 1)‖ ^ 2 ≤
      (32 / 25) * ‖baseCoeff (n + 1)‖ ^ 2 + (2 / 25) * ‖baseCoeff n‖ ^ 2 := by
  rw [fourTrial_succ, norm_neg]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  nlinarith only [sq_nonneg ((4 / 5 : ℝ) * ‖baseCoeff (n + 1)‖ -
    (1 / 5 : ℝ) * ‖baseCoeff n‖)]

private theorem four_base_tail (ha : BaseEnergy exactMass) (a L : ℕ) :
    (∑ k ∈ Finset.range L, ‖baseCoeff (a + k)‖ ^ 2) ≤ exactMass - basePrefix a := by
  have h := ha.bound (a + L)
  unfold basePrefix at h ⊢
  rw [Finset.sum_range_add] at h
  rw [le_sub_iff_add_le, add_comm]
  exact h

private theorem fourTrial_tail (ha : BaseEnergy exactMass) (L : ℕ) :
    (∑ k ∈ Finset.range L, ‖trialCoeff fourTrial (2 + k)‖ ^ 2) ≤
      (32 / 25) * (exactMass - basePrefix 2) + (2 / 25) * (exactMass - basePrefix 1) := by
  calc
    _ ≤ ∑ k ∈ Finset.range L,
        ((32 / 25) * ‖baseCoeff (2 + k)‖ ^ 2 + (2 / 25) * ‖baseCoeff (1 + k)‖ ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro k _
      rw [show 2 + k = (1 + k) + 1 by omega]
      exact fourTrial_succ_le (1 + k)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (four_base_tail ha 2 L) (by norm_num))
        (mul_le_mul_of_nonneg_left (four_base_tail ha 1 L) (by norm_num))

theorem defect_trial_four (ha : BaseEnergy exactMass) (g : ℝ)
    (hg : baseCoeff 1 = ((g - 1 : ℝ) : ℂ)) :
    hardyDefect ≤ 1 / 25 + ((4 / 5) * (1 - g) - 1 / 5) ^ 2 +
      (32 / 25) * (exactMass - 1 - (1 - g) ^ 2) + (2 / 25) * (exactMass - 1) := by
  have hb : basePrefix 2 = 1 + (1 - g) ^ 2 := by
    change (∑ k ∈ Finset.range (1 + 1), ‖baseCoeff k‖ ^ 2) = _
    rw [Finset.sum_range_succ, Finset.sum_range_one, baseCoeff_zero, norm_one, one_pow,
      hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hp : PrefixBound fourTrial (1 / 25 + ((4 / 5) * (1 - g) - 1 / 5) ^ 2 +
      (32 / 25) * (exactMass - 1 - (1 - g) ^ 2) + (2 / 25) * (exactMass - 1)) := by
    intro L
    simp only [← trialCoeff_eq]
    have ht := fourTrial_tail ha L
    rw [hb, basePrefix_one] at ht
    calc
      _ ≤ ∑ k ∈ Finset.range (2 + L), ‖trialCoeff fourTrial k‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (show L ≤ 2 + L by omega)) (fun _ _ _ => sq_nonneg _)
      _ = (∑ k ∈ Finset.range (1 + 1), ‖trialCoeff fourTrial k‖ ^ 2) +
          ∑ k ∈ Finset.range L, ‖trialCoeff fourTrial (2 + k)‖ ^ 2 :=
        Finset.sum_range_add (fun k => ‖trialCoeff fourTrial k‖ ^ 2) 2 L
      _ ≤ _ := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, fourTrial_zero, fourTrial_one g hg]
        linarith only [ht]
  obtain ⟨E, hE, hle⟩ := prefixBound_iff_residual.mp hp
  exact hE.defect_le.trans hle

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
