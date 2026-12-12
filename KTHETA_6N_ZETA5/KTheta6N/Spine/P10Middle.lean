import KTheta6N.Spine.P9Middle
import KTheta6N.Spine.CHAIN_ZETA_5_IRRAT_CUSTOM

/-!
Candidate reduction of the remaining middle-prime modular root inequality.
The concrete class-count comparison remains an explicit hypothesis.
No local Lean execution or new axiom is used.
-/

open Finset
open scoped BigOperators
open Filter

noncomputable section
namespace KTheta.Phase10Middle

/-- The canonical nonnegative representative of the pair of residues
`r` and `p-r`. The caller supplies `r < p`. -/
def classRep (p r : ℕ) : ℕ := min r (p-r)

theorem classRep_mem (p r : ℕ) (hr : r < p) :
    classRep p r ∈ Finset.range (p/2+1) := by
  unfold classRep
  simp only [Finset.mem_range, min_def]
  split_ifs <;> omega

theorem classRep_eq_or_complement (p r : ℕ) (hr : r < p) :
    classRep p r = r ∨ classRep p r + r = p := by
  unfold classRep
  simp only [min_def]
  split_ifs <;> omega

theorem classRep_eq_zero_iff (p r : ℕ) (hr : r < p) :
    classRep p r = 0 ↔ r = 0 := by
  unfold classRep
  simp only [min_def]
  split_ifs <;> omega

/-- In a nonzero class, two greedy row values are bounded by its first
slot plus the multiplicities used in those rows. -/
theorem pair_bound_nonzero (n p a b c : ℕ)
    (hc : c ∈ Finset.range (p/2+1)) (hc0 : c ≠ 0) :
    ((Phase5Middle.frozenValue n p a : ℚ) +
      (Phase5Middle.frozenValue n p b : ℚ))/2 ≤
      (Normalization.Profile.alpha n p c : ℚ) +
        (Phase5Middle.frozenCounts n p a c : ℚ) +
        (Phase5Middle.frozenCounts n p b c : ℚ) := by
  have ha := Phase5Middle.frozenValue_le_slot n p a c hc
  have hb := Phase5Middle.frozenValue_le_slot n p b c hc
  simp only [Normalization.Profile.classScale, if_neg hc0, one_mul] at ha hb
  have ha' : (Phase5Middle.frozenValue n p a : ℚ) ≤
      (Normalization.Profile.alpha n p c : ℚ) +
        2*(Phase5Middle.frozenCounts n p a c : ℚ) := by
    exact_mod_cast ha
  have hb' : (Phase5Middle.frozenValue n p b : ℚ) ≤
      (Normalization.Profile.alpha n p c : ℚ) +
        2*(Phase5Middle.frozenCounts n p b c : ℚ) := by
    exact_mod_cast hb
  linarith

/-- In the zero class the square-class multiplicity is two. -/
theorem pair_bound_zero (n p a b : ℕ) :
    ((Phase5Middle.frozenValue n p a : ℚ) +
      (Phase5Middle.frozenValue n p b : ℚ))/2 ≤
      2*((Normalization.Profile.alpha n p 0 : ℚ) +
        (Phase5Middle.frozenCounts n p a 0 : ℚ) +
        (Phase5Middle.frozenCounts n p b 0 : ℚ)) := by
  have hc : 0 ∈ Finset.range (p/2+1) := Finset.mem_range.mpr (by omega)
  have ha := Phase5Middle.frozenValue_le_slot n p a 0 hc
  have hb := Phase5Middle.frozenValue_le_slot n p b 0 hc
  simp only [Normalization.Profile.classScale, if_pos rfl] at ha hb
  have ha' : (Phase5Middle.frozenValue n p a : ℚ) ≤
      2*((Normalization.Profile.alpha n p 0 : ℚ) +
        2*(Phase5Middle.frozenCounts n p a 0 : ℚ)) := by
    exact_mod_cast ha
  have hb' : (Phase5Middle.frozenValue n p b : ℚ) ≤
      2*((Normalization.Profile.alpha n p 0 : ℚ) +
        2*(Phase5Middle.frozenCounts n p b 0 : ℚ)) := by
    exact_mod_cast hb
  linarith

/-- Unproved finite counting input: each residue is represented by a
frozen square class whose concrete root count dominates its class budget.
The subtraction on the right is in the rationals. -/
def ClassRootLowerBound (n p : ℕ) : Prop :=
  ∀ (a b : Fin (6*n)) (z : ZMod p),
    ∃ c ∈ Finset.range (p/2+1),
      (if c = 0 then (2 : ℚ) else 1) *
        ((Normalization.Profile.alpha n p c : ℚ) +
          (Phase5Middle.frozenCounts n p a.val c : ℚ) +
          (Phase5Middle.frozenCounts n p b.val c : ℚ)) ≤
      ((if z = 0 then 5 else 0) +
        ((Phase9Middle.entryRoots n p a b).filter fun γ : ℤ => (γ : ZMod p) = z).card +
        ((Phase9Middle.entryRoots n p a b).filter fun γ : ℤ => (γ : ZMod p) = -z).card : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) z).card

/-- The frozen greedy inequalities reduce the former root-cutoff premise
to the explicit class-count lower bound. -/
theorem root_cutoff_of_class_root_lower (n p : ℕ)
    (hclass : ClassRootLowerBound n p) :
    ∀ (a b : Fin (6*n)) (z : ZMod p),
      ((Phase5Middle.frozenValue n p a.val : ℚ) +
        (Phase5Middle.frozenValue n p b.val : ℚ))/2 ≤
      ((if z = 0 then 5 else 0) +
        ((Phase9Middle.entryRoots n p a b).filter fun γ : ℤ => (γ : ZMod p) = z).card +
        ((Phase9Middle.entryRoots n p a b).filter fun γ : ℤ => (γ : ZMod p) = -z).card : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) z).card := by
  intro a b z
  obtain ⟨c, hc, hcount⟩ := hclass a b z
  by_cases hzero : c = 0
  · subst c
    simp only [if_pos rfl] at hcount
    exact (pair_bound_zero n p a.val b.val).trans hcount
  · simp only [if_neg hzero, one_mul] at hcount
    exact (pair_bound_nonzero n p a.val b.val c hc hzero).trans hcount

/-- The middle Gauss estimate follows from the still-explicit combinatorial
class-count input. This is not yet the coefficient theorem. -/
theorem F_GV_of_class_root_lower (n p : ℕ) [Fact p.Prime]
    (hn : Normalization.Profile.localThreshold ≤ n) (hsmall : n < 108*p)
    (hclass : ClassRootLowerBound n p) :
    Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ) :=
  Phase9Middle.F_GV_of_entryRoot_counts n p hn hsmall
    (root_cutoff_of_class_root_lower n p hclass)

/-- A uniform proof of the remaining finite class-count statement supplies
the original eventual middle-prime coefficient hypothesis. -/
theorem middleCoefficients_of_class_root_lower
    (hclass : ∀ n p : ℕ, Normalization.Profile.localThreshold ≤ n →
      p.Prime → n < 108*p → p ≤ 3*n → ClassRootLowerBound n p) :
    CustomChain.MiddleCoefficients := by
  unfold CustomChain.MiddleCoefficients
  filter_upwards [eventually_ge_atTop Normalization.Profile.localThreshold] with n hn
  intro p hp hsmall hmid i
  letI : Fact p.Prime := ⟨hp⟩
  exact CustomMiddle.coeff_for_frozen_profile n p hn hsmall hmid
    (F_GV_of_class_root_lower n p hn hsmall (hclass n p hn hp hsmall hmid)) i

end KTheta.Phase10Middle
end
