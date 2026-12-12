import KTheta6N.Spine.P7Middle
import KTheta6N.Spine.P3Middle

/-!
Candidate assembly: the previously audited greedy deficit bound and the
constructed-row determinant theorem imply a conditional middle Gauss bound.
The actual multiset factorizations and modular root-count inequalities remain
explicit assumptions. This is not a proof of the middle coefficient input.
No local Lean execution was performed.
-/

open Polynomial Finset
open scoped BigOperators

noncomputable section
namespace KTheta.Phase8Middle

/-- The integer greedy deficit bound, lifted to rational finite-row indices. -/
theorem frozen_deficit_bound_rat (n p : ℕ) :
    (∑ j : Fin (6*n), max 0
      ((Normalization.Profile.middleLevel n p : ℚ) -
        (Phase5Middle.frozenValue n p j.val : ℚ))) ≤
      ((∑ c ∈ Finset.range (p/2+1),
        Normalization.Profile.middleDeficit n p c : ℤ) : ℚ) := by
  have hint : (∑ j : Fin (6*n), max 0
      (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j.val)) ≤
      ∑ c ∈ Finset.range (p/2+1), Normalization.Profile.middleDeficit n p c := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => max 0
        (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j))
      (6*n)]
    simpa only [Phase7Middle.classes] using Phase7Middle.frozen_deficit_bound n p
  have hcast : ((∑ j : Fin (6*n), max 0
      (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j.val) : ℤ) : ℚ) ≤
      ((∑ c ∈ Finset.range (p/2+1),
        Normalization.Profile.middleDeficit n p c : ℤ) : ℚ) := by
    exact_mod_cast hint
  calc
    _ ≤ ∑ j : Fin (6*n), ((max 0
        (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j.val) : ℤ) : ℚ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply max_le
      · exact_mod_cast (le_max_left (0 : ℤ)
          (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j.val))
      · exact_mod_cast (le_max_right (0 : ℤ)
          (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j.val))
    _ = ((∑ j : Fin (6*n), max 0
        (Normalization.Profile.middleLevel n p - Phase5Middle.frozenValue n p j.val) : ℤ) : ℚ) := by
      simp only [Int.cast_sum]
    _ ≤ _ := hcast

/-- The fixed greedy rows and fixed greedy weights meet the degree and deficit
budgets. Factorizations and modular root-count estimates are still required. -/
theorem F_GV_of_frozen_root_counts (n p : ℕ) [Fact p.Prime]
    (hn : Normalization.Profile.localThreshold ≤ n) (hsmall : n < 108*p)
    (M : Fin (6*n) → Fin (6*n) → Multiset ℤ)
    (hM : ∀ a b, Apery.tpol (M a b) = Family.D n ^ 5 *
      Phase2Middle.row (Finset.range (p/2+1)) (Phase5Middle.frozenCounts n p a.val) a.val *
      Phase2Middle.row (Finset.range (p/2+1)) (Phase5Middle.frozenCounts n p b.val) b.val)
    (hβ : ∀ a b (c : ZMod p),
      ((Phase5Middle.frozenValue n p a.val : ℚ) +
        (Phase5Middle.frozenValue n p b.val : ℚ))/2 ≤
      ((if c = 0 then 5 else 0) +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = c).card +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = -c).card : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) c).card) :
    Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ) := by
  refine Phase3Middle.F_GV_of_constructed_rows_no_card n p hn hsmall
    (Finset.range (p/2+1)) (fun j => Phase5Middle.frozenCounts n p j.val)
    ?_ (fun j => (Phase5Middle.frozenValue n p j.val : ℚ)) M hM hβ
    (frozen_deficit_bound_rat n p)
  intro j
  exact (Phase5Middle.frozenCounts_sum n p j.val).le

end KTheta.Phase8Middle
end
