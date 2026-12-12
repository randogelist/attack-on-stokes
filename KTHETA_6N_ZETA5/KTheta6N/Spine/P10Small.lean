import KTheta6N.Spine.P7Small
import KTheta6N.Spine.P9Comparison

/-!
Candidate reduction for small primes: the concrete basis rows supply extra
vanishing at retained poles. Only estimates at indices at least both row
indices remain. Polynomial-part values and the remaining active residues
are explicit hypotheses. This file has not been compiled or axiom-audited.
-/

open Filter Polynomial
open scoped BigOperators

noncomputable section
namespace KTheta.Phase10Small

/-- Every positive index below the row degree is a root of the monic row
when evaluated at its negative-square node. -/
theorem monicRow_eval_node_zero (i a : ℕ) (ha : 1 ≤ a) (hai : a < i) :
    (Phase3Small.monicRow i).eval (-(a : ℚ)^2) = 0 := by
  have hi : i ≠ 0 := by omega
  have hz : (Family.D (i-1)).eval (-(a : ℚ)^2) = 0 := by
    rw [NormMiddle.D_eq]
    exact Apery.eval_D_eq_zero (Finset.mem_Icc.mpr ⟨ha, by omega⟩)
  simp [Phase3Small.monicRow, hi, hz]

/-- If either row vanishes at a positive pole, so does the actual residue. -/
theorem residue_zero_of_row (n : ℕ) (i j : Fin (6*n)) (a : ℕ)
    (ha : 1 ≤ a) (ha8 : a ≤ 8*n) (hrow : a < i.val ∨ a < j.val) :
    Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
      (Apery.PlK (8*n)) (a : ℤ) = 0 := by
  have haI : a ∈ Finset.Icc 1 (8*n) := Finset.mem_Icc.mpr ⟨ha, ha8⟩
  have hr : (a : ℤ) ∈ Apery.PlK (8*n) := by
    unfold Apery.PlK
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ haI)
  rw [Phase2Small.signed_pole_residue n _ (a : ℤ) hr]
  rcases hrow with hi | hj
  · have hz := monicRow_eval_node_zero i.val a ha hi
    simp [Phase5Small.entryNumerator, hz]
  · have hz := monicRow_eval_node_zero j.val a ha hj
    simp [Phase5Small.entryNumerator, hz]

/-- The concrete entry valuation only requires bounds at active retained
positive poles, in addition to the polynomial-part value estimates. -/
theorem concrete_entry_of_values_and_active_poles (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hvalues : ∀ m ≤ 34*n+1,
      Apery.VG p ((Apery.polyPart
        (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n))).eval (m : ℚ))
          (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hactive : ∀ a : ℕ, n < a → a ≤ 8*n → i.val ≤ a → j.val ≤ a →
      Apery.VG p (Apery.resP
        (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) (a : ℤ))
        (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Phase3Small.concreteMatrix n i j) (CustomSmallEntry.entryDepth n p) := by
  apply Phase7Small.concrete_entry_of_values_and_positive_retained n p i j hvalues
  intro a han ha8
  by_cases hi : a < i.val
  · rw [residue_zero_of_row n i j a (by omega) ha8 (Or.inl hi)]
    exact Apery.VG.zero _
  · by_cases hj : a < j.val
    · rw [residue_zero_of_row n i j a (by omega) ha8 (Or.inr hj)]
      exact Apery.VG.zero _
    · exact hactive a han ha8 (by omega) (by omega)

/-- Both remaining small-prime bounds are explicit for the actual matrix. -/
def ActiveEntryBounds : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 108*p ≤ n →
    ∀ i j : Fin (6*n),
      (∀ m ≤ 34*n+1,
        Apery.VG p ((Apery.polyPart
          (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
          (Apery.PlK (8*n))).eval (m : ℚ))
          (-(2 * (Nat.log p (34*n+2) : ℚ)))) ∧
      (∀ a : ℕ, n < a → a ≤ 8*n → i.val ≤ a → j.val ≤ a →
        Apery.VG p (Apery.resP
          (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
          (Apery.PlK (8*n)) (a : ℤ))
          (-(Nat.log p (34*n+2) : ℚ)))

/-- Active-entry estimates imply the existing small-coefficient input. -/
theorem frozenSmall_of_active_entry_bounds (h : ActiveEntryBounds) :
    CustomSmall.FrozenSmallCoefficientBound := by
  apply Phase5Small.frozenSmall_of_matrix_entry_depth
  filter_upwards [h] with n hn
  intro p hp hcut i j
  letI : Fact p.Prime := ⟨hp⟩
  exact concrete_entry_of_values_and_active_poles n p i j
    (hn p hp hcut i j).1 (hn p hp hcut i j).2


/-- The audited six-input chain with its small input reduced to active
entry bounds. The remaining five coefficient, analytic and rate inputs
are still explicit. -/
theorem irrational_of_active_entry_bounds
    (hsmall : ActiveEntryBounds)
    (hmiddle : CustomChain.MiddleCoefficients)
    (hhigh : CustomChain.HighCoefficients)
    (htail : CustomChain.TailCoefficients)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  Phase9.Comparison.irrational_of_six_inputs
    (frozenSmall_of_active_entry_bounds hsmall) hmiddle hhigh htail hconfig hmiddleRate

end KTheta.Phase10Small
end
