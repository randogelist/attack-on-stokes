import KTheta6N.Spine.P2Middle

/-!
# Middle-prime root-cardinality reduction

Candidate only: not yet checked by the user's native Lean compiler. The
root multiset itself, the square-class multiplicity allocation, the beta
inequalities, and the deficit inequality are still explicit hypotheses.
This file aims to discharge the separate multiset cardinality obligation from
the exact polynomial identity and the degree bound already required of rows.
-/

open Polynomial Finset
open scoped BigOperators

noncomputable section
namespace KTheta.Phase3Middle

theorem tpol_cons (a : ℤ) (M : Multiset ℤ) :
    Apery.tpol (a ::ₘ M) = (X + C ((a : ℚ)^2)) * Apery.tpol M := by
  simp [Apery.tpol]

theorem tpol_monic (M : Multiset ℤ) : (Apery.tpol M).Monic := by
  induction M using Multiset.induction_on with
  | empty => simp [Apery.tpol]
  | @cons a M ih =>
      rw [tpol_cons]
      exact (monic_X_add_C _).mul ih

theorem tpol_natDegree (M : Multiset ℤ) : (Apery.tpol M).natDegree = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [Apery.tpol]
  | @cons a M ih =>
      rw [tpol_cons, (monic_X_add_C _).natDegree_mul (tpol_monic M),
        natDegree_X_add_C, ih, Multiset.card_cons]
      omega

/-- The degree condition already imposed on the basis supplies the 17n
root-cardinality budget once the claimed root factorization is provided. -/
theorem root_card_of_factorization (n : ℕ)
    (E : Fin (6*n) → ℚ[X])
    (hE : ∀ a, (E a).natDegree < 6*n)
    (M : Fin (6*n) → Fin (6*n) → Multiset ℤ)
    (hM : ∀ a b, Apery.tpol (M a b) = Family.D n ^ 5 * E a * E b) :
    ∀ a b, (M a b).card ≤ 17*n := by
  intro a b
  have hD : (Family.D n ^ 5).natDegree = 5*n := by
    simp only [natDegree_pow, NormMiddle.D_eq, Apery.natDegree_D]
  have hd₁ : (Family.D n ^ 5 * E a * E b).natDegree ≤
      (Family.D n ^ 5 * E a).natDegree + (E b).natDegree :=
    Polynomial.natDegree_mul_le
  have hd₂ : (Family.D n ^ 5 * E a).natDegree ≤
      (Family.D n ^ 5).natDegree + (E a).natDegree :=
    Polynomial.natDegree_mul_le
  have he₁ := hE a
  have he₂ := hE b
  have hf : (M a b).card = (Family.D n ^ 5 * E a * E b).natDegree := by
    rw [← tpol_natDegree, hM a b]
  rw [hD] at hd₂
  omega

/-- The middle Gauss bound follows without separately assuming a cardinality
budget; allocation, root factorizations, root counts and deficit remain. -/
theorem F_GV_of_constructed_rows_no_card (n p : ℕ) [Fact p.Prime]
    (hn : Normalization.Profile.localThreshold ≤ n) (hsmall : n < 108*p)
    (s : Finset ℕ) (m : Fin (6*n) → ℕ → ℕ)
    (hm : ∀ j, ∑ c ∈ s, m j c ≤ j.val)
    (t : Fin (6*n) → ℚ)
    (M : Fin (6*n) → Fin (6*n) → Multiset ℤ)
    (hM : ∀ a b, Apery.tpol (M a b) =
      Family.D n ^ 5 * Phase2Middle.row s (m a) a.val * Phase2Middle.row s (m b) b.val)
    (hβ : ∀ a b (c : ZMod p), (t a+t b)/2 ≤
      ((if c = 0 then 5 else 0) +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = c).card +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = -c).card : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) c).card)
    (hdeficit : ∑ a, max 0 ((Normalization.Profile.middleLevel n p : ℚ) - t a) ≤
      ((∑ c ∈ Finset.range (p/2+1),
        Normalization.Profile.middleDeficit n p c : ℤ) : ℚ)) :
    Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ) := by
  let E : Fin (6*n) → ℚ[X] := fun j => Phase2Middle.row s (m j) j.val
  have he := (Phase2Middle.row_basis (6*n) s m hm).1
  have hc := root_card_of_factorization n E he M hM
  exact Phase2Middle.F_GV_of_constructed_rows n p hn hsmall s m hm t M hM hc hβ hdeficit

end KTheta.Phase3Middle
end
