import FRONTIER_PRIME.Euler.CompletionDivisor
import Mathlib.Analysis.Complex.JensenFormula

/-! Compare the multiplicity indices of entire zeros with the divisor sum
in Jensen's inequality. Both conventions assign zero to infinite order. -/

namespace FrontierPrime.Expanded
open Metric MeromorphicOn
set_option autoImplicit false

private theorem divisor_eq_nat_order {Q : ℂ → ℂ} {B : Set ℂ}
    (ha : AnalyticOnNhd ℂ Q B) {z : ℂ} (hz : z ∈ B) :
    MeromorphicOn.divisor Q B z = (analyticOrderNatAt Q z : ℤ) := by
  rw [ha.divisor_apply hz, analyticOrderNatAt]
  cases analyticOrderAt Q z using ENat.recTopCoe <;> rfl

private theorem zero_pair_injective (Q : ℂ → ℂ) :
    Function.Injective (fun i : EntireZeroIndex Q =>
      (⟨i.1.val, i.2.val⟩ : Σ _ : ℂ, ℕ)) := by
  rintro ⟨⟨z, hz⟩, ⟨k, hk⟩⟩ ⟨⟨w, hw⟩, ⟨j, hj⟩⟩ h
  have hzw : z = w := congrArg (fun p : (Σ _ : ℂ, ℕ) => p.1) h
  have hkj : k = j := congrArg (fun p : (Σ _ : ℂ, ℕ) => p.2) h
  subst w
  subst j
  rfl

/-- Every chosen index gives a distinct pair consisting of a support point
and a natural number strictly less than its order. -/
theorem count_le_divisor {Q : ℂ → ℂ} (hd : Differentiable ℂ Q) (h0 : Q 0 ≠ 0)
    {R : ℝ} (hR : 0 < R) (S : Finset (EntireZeroIndex Q))
    (hS : ∀ i ∈ S, ‖i.1.val‖ ≤ R) :
    (S.card : ℤ) ≤ ∑ᶠ u, MeromorphicOn.divisor Q (Metric.closedBall 0 R) u := by
  classical
  -- The comparison itself does not need the two extra hypotheses of Jensen's inequality.
  clear h0 hR
  let B := closedBall (0 : ℂ) R
  let D := MeromorphicOn.divisor Q B
  have ha : AnalyticOnNhd ℂ Q B := fun z _ => hd.analyticAt z
  have hD : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  let T : Finset (Σ _ : ℂ, ℕ) :=
    hD.toFinset.sigma fun z => Finset.range (analyticOrderNatAt Q z)
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun i : EntireZeroIndex Q => (⟨i.1.val, i.2.val⟩ : Σ _ : ℂ, ℕ)) ?_
      (zero_pair_injective Q).injOn
    intro i hi
    have hz : i.1.val ∈ B := by
      simpa only [B, mem_closedBall, dist_eq_norm, sub_zero] using hS i hi
    change (⟨i.1.val, i.2.val⟩ : Σ _ : ℂ, ℕ) ∈ T
    unfold T
    refine Finset.mem_sigma.mpr ⟨hD.mem_toFinset.mpr ?_, Finset.mem_range.mpr i.2.isLt⟩
    change D i.1.val ≠ 0
    have hp : 0 < analyticOrderNatAt Q i.1.val :=
      lt_of_le_of_lt (Nat.zero_le _) i.2.isLt
    rw [show D i.1.val = _ from divisor_eq_nat_order ha hz]
    exact_mod_cast hp.ne'
  have htotal : (T.card : ℤ) = ∑ᶠ u, D u := by
    rw [finsum_eq_sum (fun z => D z) hD]
    simp only [T, Finset.card_sigma, Finset.card_range, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro z hz
    exact (divisor_eq_nat_order ha (D.supportWithinDomain (hD.mem_toFinset.mp hz))).symm
  exact (show (S.card : ℤ) ≤ (T.card : ℤ) by exact_mod_cast hcard).trans htotal.le

theorem small_finite {Q : ℂ → ℂ} (hd : Differentiable ℂ Q) (h0 : Q 0 ≠ 0) :
    Set.Finite {i : EntireZeroIndex Q | ‖i.1.val‖ ≤ 1} := by
  classical
  let d : ℤ := ∑ᶠ u, MeromorphicOn.divisor Q (Metric.closedBall 0 1) u
  by_contra h
  have hi : Set.Infinite {i : EntireZeroIndex Q | ‖i.1.val‖ ≤ 1} := h
  obtain ⟨S, hS, hcard⟩ := hi.exists_subset_card_eq (d.toNat + 1)
  have hle : (S.card : ℤ) ≤ d :=
    count_le_divisor hd h0 (R := 1) one_pos S (fun _ hi => hS hi)
  omega

end FrontierPrime.Expanded
