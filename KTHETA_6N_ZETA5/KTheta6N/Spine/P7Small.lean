import KTheta6N.Spine.P6Small

/-!
Candidate reduction of the small-prime residue obligations to one sign and
the retained range n < a <= 8n.  This file requires the user's external
Lean build and axiom audit. It does not establish the retained-pole bounds
or the polynomial-part value estimates.
-/

open Polynomial

namespace KTheta.Phase7Small

noncomputable section

/-- Pullback residues at opposite signed poles agree exactly. -/
theorem signed_residue_even (K : ℕ) (P : ℚ[X]) (a : ℕ)
    (ha : 1 ≤ a) (haK : a ≤ K) :
    Apery.resP (Apery.pull K P) (Apery.PlK K) (-(a : ℤ)) =
      Apery.resP (Apery.pull K P) (Apery.PlK K) (a : ℤ) := by
  have haI : a ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨ha, haK⟩
  have hp : (a : ℤ) ∈ Apery.PlK K := by
    unfold Apery.PlK
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ haI)
  have hm : (-(a : ℤ)) ∈ Apery.PlK K := by
    unfold Apery.PlK
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ haI)
  rw [Apery.resP_pull K P hm (by omega),
    Apery.resP_pull K P hp (by omega)]
  have hfour : (-(a : ℚ))^4 = (a : ℚ)^4 := by ring
  simp only [Int.cast_neg, Int.cast_natCast, neg_sq, hfour]

/-- All signed-pole estimates follow from bounds at positive retained
indices. The actual low-pole vanishing and sign symmetry are supplied by
the audited Phase 6 lemmas and `signed_residue_even` respectively. -/
theorem all_residues_of_positive_retained (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hretained : ∀ a : ℕ, n < a → a ≤ 8*n →
      Apery.VG p (Apery.resP
        (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) (a : ℤ))
        (-(Nat.log p (34*n+2) : ℚ))) :
    ∀ r ∈ Apery.PlK (8*n), Apery.VG p
      (Apery.resP (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) r) (-(Nat.log p (34*n+2) : ℚ)) := by
  intro r hr
  rw [Apery.PlK, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hr
  rcases hr with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have ha' := Finset.mem_Icc.mp ha
    by_cases han : a ≤ n
    · rw [Phase6Small.residue_zero_positive_small n i j a ha'.1 han]
      exact Apery.VG.zero _
    · exact hretained a (by omega) ha'.2
  · have ha' := Finset.mem_Icc.mp ha
    by_cases han : a ≤ n
    · rw [Phase6Small.residue_zero_negative_small n i j a ha'.1 han]
      exact Apery.VG.zero _
    · rw [signed_residue_even (8*n) (Phase5Small.entryNumerator n i j)
        a ha'.1 ha'.2]
      exact hretained a (by omega) ha'.2

/-- The concrete small-prime entry bound now needs only the polynomial-part
values and the positive retained-pole estimates. Both remain explicit. -/
theorem concrete_entry_of_values_and_positive_retained (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hvalues : ∀ m ≤ 34*n+1,
      Apery.VG p ((Apery.polyPart
        (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n))).eval (m : ℚ))
          (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hretained : ∀ a : ℕ, n < a → a ≤ 8*n →
      Apery.VG p (Apery.resP
        (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) (a : ℤ))
        (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Phase3Small.concreteMatrix n i j) (CustomSmallEntry.entryDepth n p) :=
  Phase6Small.concrete_entry_of_values_and_residues n p i j hvalues
    (all_residues_of_positive_retained n p i j hretained)

end
end KTheta.Phase7Small
