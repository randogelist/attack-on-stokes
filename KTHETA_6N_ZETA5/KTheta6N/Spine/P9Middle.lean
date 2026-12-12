import KTheta6N.Spine.P8Middle

/-!
Candidate construction of the actual middle root multiset. The modular
root-count inequality is still an explicit premise of the final theorem.
These declarations have not been compiled or axiom-audited.
-/

open Polynomial Finset
open scoped BigOperators

noncomputable section
namespace KTheta.Phase9Middle

/-- The squared-root polynomial of repeated copies of one integer. -/
theorem tpol_replicate (r : ℕ) (c : ℤ) :
    Apery.tpol (Multiset.replicate r c) = (X + C ((c : ℚ)^2))^r := by
  simp [Apery.tpol, Multiset.map_replicate, Multiset.prod_replicate]

/-- `tpol` sends a finite multiset sum to the corresponding polynomial product. -/
theorem tpol_sum (s : Finset ℕ) (f : ℕ → Multiset ℤ) :
    Apery.tpol (∑ j ∈ s, f j) = ∏ j ∈ s, Apery.tpol (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Apery.tpol]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.prod_insert ha, Apery.tpol_add, ih]

def classRoots (s : Finset ℕ) (m : ℕ → ℕ) : Multiset ℤ :=
  ∑ c ∈ s, Multiset.replicate (m c) (c : ℤ)

theorem tpol_classRoots (s : Finset ℕ) (m : ℕ → ℕ) :
    Apery.tpol (classRoots s m) = Phase2Middle.pack s m := by
  simp [classRoots, tpol_sum, tpol_replicate, Phase2Middle.pack]

def rowRoots (s : Finset ℕ) (m : ℕ → ℕ) (i : ℕ) : Multiset ℤ :=
  Multiset.replicate (i - ∑ c ∈ s, m c) 0 + classRoots s m

theorem tpol_rowRoots (s : Finset ℕ) (m : ℕ → ℕ) (i : ℕ) :
    Apery.tpol (rowRoots s m i) = Phase2Middle.row s m i := by
  simp [rowRoots, Apery.tpol_add, tpol_replicate, tpol_classRoots,
    Phase2Middle.row]

def DRoots (n : ℕ) : Multiset ℤ := classRoots (Finset.Icc 1 n) (fun _ => 1)

theorem tpol_DRoots (n : ℕ) : Apery.tpol (DRoots n) = Family.D n := by
  simp [DRoots, tpol_classRoots, Phase2Middle.pack, Family.D]

/-- Five copies of the denominator roots and the two frozen row multisets. -/
def entryRoots (n p : ℕ) (a b : Fin (6*n)) : Multiset ℤ :=
  (∑ _ ∈ Finset.range 5, DRoots n) +
    rowRoots (Finset.range (p/2+1)) (Phase5Middle.frozenCounts n p a.val) a.val +
    rowRoots (Finset.range (p/2+1)) (Phase5Middle.frozenCounts n p b.val) b.val

theorem tpol_entryRoots (n p : ℕ) (a b : Fin (6*n)) :
    Apery.tpol (entryRoots n p a b) = Family.D n ^ 5 *
      Phase2Middle.row (Finset.range (p/2+1)) (Phase5Middle.frozenCounts n p a.val) a.val *
      Phase2Middle.row (Finset.range (p/2+1)) (Phase5Middle.frozenCounts n p b.val) b.val := by
  have hfive : Apery.tpol (∑ _ ∈ Finset.range 5, DRoots n) = Family.D n ^ 5 := by
    rw [tpol_sum (Finset.range 5) (fun _ : ℕ => DRoots n)]
    simp only [tpol_DRoots, Finset.prod_const, Finset.card_range]
  simp only [entryRoots, Apery.tpol_add, hfive, tpol_rowRoots]

/-- Concrete frozen root multisets discharge the factorization input. The
modular root-count lower bound still has to be proved independently. -/
theorem F_GV_of_entryRoot_counts (n p : ℕ) [Fact p.Prime]
    (hn : Normalization.Profile.localThreshold ≤ n) (hsmall : n < 108*p)
    (hβ : ∀ a b (c : ZMod p),
      ((Phase5Middle.frozenValue n p a.val : ℚ) +
        (Phase5Middle.frozenValue n p b.val : ℚ))/2 ≤
      ((if c = 0 then 5 else 0) +
        ((entryRoots n p a b).filter fun γ : ℤ => (γ : ZMod p) = c).card +
        ((entryRoots n p a b).filter fun γ : ℤ => (γ : ZMod p) = -c).card : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) c).card) :
    Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ) :=
  Phase8Middle.F_GV_of_frozen_root_counts n p hn hsmall
    (entryRoots n p) (tpol_entryRoots n p) hβ

end KTheta.Phase9Middle
end
