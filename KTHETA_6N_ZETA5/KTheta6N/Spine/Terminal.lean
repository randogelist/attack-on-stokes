import KTheta6N.Spine.HighThirdLowBackground
import KTheta6N.Spine.HighBandActualWeights

/-!
For 7n ≤ p ≤ 8n all nonzero exposed classes are protected. The actual
integral low-only residual therefore suffices for the raw determinant
bound, even when the exceptional pole p is selected.
-/

open Finset KTheta
open scoped BigOperators

namespace KTheta6N
noncomputable section

/-- At most 8n−p selected poles cost two units. Only p costs one unit. -/
private theorem terminal_sum_bound (n p : ℕ) (h16 : 16*n < 3*p)
    (h7 : 7*n ≤ p) (h8 : p ≤ 8*n) (T : Finset ℕ) (hT : T ⊆ Family.poles n) :
    (Normalization.Profile.highRaw n p : ℚ) ≤
      ∑ a ∈ T, ((if p < a then (-2 : ℚ) else 0) +
        (if a = p then (-1 : ℚ) else 0)) := by
  have hh : (T.filter (fun a => p < a)).card ≤ 8*n-p := by
    rw [← ThirdBandGeometry.high_poles_card n p h16]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨haT, hpa⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hT haT, hpa⟩
  have hz : (T.filter (fun a => a = p)).card ≤ 1 := by
    have hs : T.filter (fun a => a = p) ⊆ ({p} : Finset ℕ) := by
      intro a ha
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2
    simpa only [Finset.card_singleton] using Finset.card_le_card hs
  have hi : Normalization.Profile.highRaw n p ≤
      ((T.filter (fun a => p < a)).card : ℤ) * (-2) +
      ((T.filter (fun a => a = p)).card : ℤ) * (-1) := by
    rw [HighBandArithmetic.third_band_raw_charge n p h16 h8,
      min_eq_right (show 8*(n : ℤ) - (p : ℤ) ≤ n by omega)]
    omega
  have he :
      (∑ a ∈ T, ((if p < a then (-2 : ℚ) else 0) +
        (if a = p then (-1 : ℚ) else 0))) =
      (∑ _a ∈ T.filter (fun a => p < a), (-2 : ℚ)) +
      (∑ _a ∈ T.filter (fun a => a = p), (-1 : ℚ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  rw [he, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  exact_mod_cast hi

/-- The terminal prime interval satisfies the frozen raw depth without
a group-valuation hypothesis or any collision-minor estimates. -/
theorem terminal_raw_depth (n p : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (h7 : 7*n ≤ p) (h8 : p ≤ 8*n) :
    Apery.GV p (Family.delta n) (Normalization.Profile.highRaw n p : ℚ) := by
  have h16 : 16*n < 3*p := by omega
  let r : ℕ → ℚ := fun a =>
    (if p < a then -2 else 0) + (if a = p then -1 else 0)
  refine HighPoleGrouping.actual_depth_of_group_depth n p
    (HighThirdLowBackground.exposed n p) (Normalization.Profile.highRaw n p : ℚ) ?_
  intro T hT
  have ht := Finset.mem_powerset.mp hT
  have hpoles : T ⊆ Family.poles n := by
    intro a ha
    exact (Finset.mem_filter.mp (ht ha)).1
  have hw : ∀ a ∈ T, Apery.GV p (HighRankOne.poleWeight n a) (r a) := by
    intro a ha
    rcases HighThirdLowBackground.exposed_classification n p a h16 h8 (ht ha)
      with he | ⟨s, hs, hcase⟩
    · subst a
      simpa [r] using HighBandActualWeights.third_zero_weight_depth n p hn h16 h8
    · have hsi := Finset.mem_Icc.mp hs
      have hsn : s ≤ n := by omega
      rcases hcase with he | he | ⟨_, hns⟩
      · subst a
        have hgt : p < p+s := by omega
        simpa only [r, if_pos hgt, if_neg (ne_of_gt hgt), add_zero] using
          ThirdBandRegularizedDepth.protected_high_pole_weight n p s hn h16 h8 hs hsn
      · subst a
        have hlt : p-s < p := by omega
        have hw0 : Apery.GV p (HighRankOne.poleWeight n (p-s)) 0 :=
          (ThirdBandLowDepth.protected_low_pole_weight n p s hn h16 h8 hs hsn).mono
            (by norm_num)
        simpa only [r, if_neg (not_lt_of_ge hlt.le), if_neg (ne_of_lt hlt), add_zero]
          using hw0
      · exact False.elim ((not_lt_of_ge hsn) hns)
  exact (HighThirdLowBackground.exposed_group_depth_of_weights n p hn h16 h8 T r hw).mono
    (terminal_sum_bound n p h16 h7 h8 T hpoles)

end
end KTheta6N

#print axioms KTheta6N.terminal_raw_depth
