import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_01.AffineDifference_uncompiled
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Nat.Find

/-! AX06 supplication 02: least differing coordinate, actual tail split,
and quantitative tail control. Prepared source only. -/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_exists_first_difference {b : ℕ} {σ : ℝ}
    (c d : FrontdoorCode b σ) (hne : c ≠ d) :
    ∃ j : ℕ, c.1 j ≠ d.1 j ∧ ∀ n : ℕ, n < j → c.1 n = d.1 n := by
  classical
  have hex : ∃ n : ℕ, c.1 n ≠ d.1 n := by
    by_contra h
    apply hne
    apply Subtype.ext
    funext n
    by_contra hn
    exact h ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro n hn
  by_contra h
  exact Nat.find_min hex hn h

def ax06DifferenceTail {b : ℕ} {σ : ℝ}
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (j : ℕ) : ℂ :=
  ∑' k : ℕ, ax06DifferenceTerm g c d (k + (j + 1))

theorem ax06_affine_difference_split {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (j : ℕ)
    (hprefix : ∀ n : ℕ, n < j → c.1 n = d.1 n) :
    dirichletAffineValue b σ g d - dirichletAffineValue b σ g c =
      ax06DifferenceTerm g c d j + ax06DifferenceTail g c d j := by
  classical
  have hsplit := (ax06_differenceTerm_summable hb hs ht h04 h05 g c d).sum_add_tsum_nat_add (j + 1)
  have hz : (∑ n ∈ Finset.range j, ax06DifferenceTerm g c d n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [ax06DifferenceTerm, ax06SignedDigit, hprefix n (Finset.mem_range.mp hn)]
  rw [Finset.sum_range_succ, hz, zero_add] at hsplit
  rw [ax06_affine_difference_eq_tsum hb hs ht h04 g c d]
  exact hsplit.symm

theorem ax06_differenceTail_norm_le {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (j : ℕ) :
    ‖ax06DifferenceTail g c d j‖ ≤
      2 * relationBound g /
        ((NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
          (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ)) := by
  have hm : Summable (fun k : ℕ => maximalDigitTerm b σ (k + (j + 1))) :=
    (summable_nat_add_iff (j + 1)).2 (h05.maximalSummable b σ hb hs ht)
  unfold ax06DifferenceTail
  calc
    _ ≤ ∑' k : ℕ, relationBound g * maximalDigitTerm b σ (k + (j + 1)) :=
      tsum_of_norm_bounded (hm.mul_left (relationBound g)).hasSum
        (fun k => ax06_differenceTerm_majorant h04 g c d (k + (j + 1)))
    _ = relationBound g * (∑' k : ℕ, maximalDigitTerm b σ (k + (j + 1))) :=
      hm.tsum_mul_left (relationBound g)
    _ ≤ relationBound g * (2 /
        ((NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
          (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ))) :=
      mul_le_mul_of_nonneg_left (h05.tail b σ hb hs ht j) (ax06_relationBound_nonneg g)
    _ = _ := by ring

end NumberTheory.FrontdoorSpecialisation2
