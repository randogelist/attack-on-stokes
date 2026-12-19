import PreLean.Spine.Admission.PAtoms
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-! A common polynomial on the dependent part of a finite prefix. -/

noncomputable section

namespace Secondgen.Admission.Nonfull

variable {ι : Type} {N : ℕ}

/-- The domain is the actual set of labels. A repeated label cannot create
a spurious polynomial relation. Index j denotes the positive shift j + 1. -/
def jets (I : Finset Index) (N : ℕ) (j : Fin N) (i : ↥I) : ℂ :=
  shiftedJet (j.val + 1) i.val

def badSites (z : Fin N → ι → ℂ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j => ¬ AlgebraicIndependent ℚ (z j)

def goodCount (z : Fin N → ι → ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => AlgebraicIndependent ℚ (z j)).card

theorem mem_badSites (z : Fin N → ι → ℂ) (j : Fin N) :
    j ∈ badSites z ↔ ¬ AlgebraicIndependent ℚ (z j) := by
  classical
  simp [badSites]

theorem counts (z : Fin N → ι → ℂ) :
    goodCount z + (badSites z).card = N := by
  classical
  unfold goodCount badSites
  rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]

private theorem relation_of_dependent (x : ι → ℂ)
    (hx : ¬ AlgebraicIndependent ℚ x) :
    ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧ MvPolynomial.aeval x P = 0 := by
  classical
  by_contra hn
  apply hx
  apply algebraicIndependent_iff.mpr
  intro P hp
  by_contra hne
  exact hn ⟨P, hne, hp⟩

/-- Multiply only finitely many witnesses. The empty product is one. -/
theorem common_relation (z : Fin N → ι → ℂ) (S : Finset (Fin N))
    (hS : ∀ j ∈ S, ¬ AlgebraicIndependent ℚ (z j)) :
    ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧ ∀ j ∈ S, MvPolynomial.aeval (z j) P = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert j S _ ih =>
    obtain ⟨P, hP, hp⟩ := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    obtain ⟨Q, hQ, hq⟩ :=
      relation_of_dependent (z j) (hS j (Finset.mem_insert_self j S))
    refine ⟨Q * P, mul_ne_zero hQ hP, ?_⟩
    intro i hi
    rw [map_mul]
    rcases Finset.mem_insert.mp hi with hij | hiS
    · subst i
      rw [hq, zero_mul]
    · rw [hp i hiS, mul_zero]

/-- One polynomial cuts out exactly the dependent sites on the prefix. -/
theorem exact_zero_set (z : Fin N → ι → ℂ) :
    ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧
      ∀ j, MvPolynomial.aeval (z j) P = 0 ↔ j ∈ badSites z := by
  obtain ⟨P, hP, hp⟩ := common_relation z (badSites z)
    (fun j hj => (mem_badSites z j).mp hj)
  refine ⟨P, hP, fun j => ⟨?_, hp j⟩⟩
  intro hv
  exact (mem_badSites z j).mpr fun h => hP (algebraicIndependent_iff.mp h P hv)

end Secondgen.Admission.Nonfull

end
