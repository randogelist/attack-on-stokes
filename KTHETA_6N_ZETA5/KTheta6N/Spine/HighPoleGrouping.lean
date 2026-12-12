import KTheta6N.Spine.DetRankExpansion

/-!
# Grouping the full determinant by selected pole set

This is an algebraic intermediate toward the compact high-prime endpoint.
It groups the already established arbitrary-background row-choice expansion
by its actual finite set of selected pole labels. The final valuation lemma
requires a bound on each *whole group*, not on individual row-choice terms.
In particular, this file does not assert a Cauchy--Binet complementary-minor
identity, a Vandermonde gain, or any of the three high-prime band budgets.
Candidate for external native Lean compilation and theorem-level axiom audit.
-/

open Finset
open scoped BigOperators

namespace KTheta.HighPoleGrouping
noncomputable section

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Pole labels used by a row choice, restricted to the available set. -/
def selected (m : ℕ) (S : Finset α) (f : Fin m → Option α) : Finset α :=
  by
    classical
    exact S.filter (fun a => ∃ i, f i = some a)

/-- Row choices with no repeated pole labels; background rows may repeat. -/
def goodChoices (m : ℕ) (S : Finset α) : Finset (Fin m → Option α) :=
  by
    classical
    exact (Fintype.piFinset (fun _ : Fin m => DetRankExpansion.labels S)).filter
      (fun f => ∀ i j a, f i = some a → f j = some a → i = j)

/-- Row choices whose selected pole set is exactly T. -/
def poleChoices (m : ℕ) (S T : Finset α) : Finset (Fin m → Option α) :=
  by
    classical
    exact (goodChoices m S).filter (fun f => selected m S f = T)

/-- The selected labels form a subset of the available labels. -/
theorem selected_subset (m : ℕ) (S : Finset α) (f : Fin m → Option α) :
    selected m S f ⊆ S := by
  classical
  exact Finset.filter_subset _ _

/-- Finite sums may be grouped by any key when the key is known to land
in the prescribed finite indexing set. Empty fibers contribute zero. -/
theorem sum_by_fibers {β γ : Type*} [DecidableEq β] [AddCommMonoid γ]
    (F : Finset α) (G : Finset β) (key : α → β) (value : α → γ)
    (hkey : ∀ a ∈ F, key a ∈ G) :
    (∑ a ∈ F, value a) =
      ∑ b ∈ G, ∑ a ∈ F.filter (fun a => key a = b), value a := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have haG : key a ∈ G := hkey a ha
  rw [Finset.sum_eq_single (key a)]
  · simp
  · intro b hb hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot haG).elim

/-- Exact partition of an arbitrary-background determinant by selected pole
set. No valuation or divisibility is assigned to an individual choice. -/
theorem determinant_grouped (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (S : Finset α) (w : α → R) (u v : α → Fin m → R) :
    (DetRankExpansion.sumMatrix m B S w u v).det =
      ∑ T ∈ S.powerset, ∑ f ∈ poleChoices m S T,
        (DetRankExpansion.chosenMatrix m B w u v f).det := by
  classical
  rw [DetRankExpansion.determinant_without_repetitions]
  change (∑ f ∈ goodChoices m S,
      (DetRankExpansion.chosenMatrix m B w u v f).det) = _
  simpa only [poleChoices] using
    (sum_by_fibers (goodChoices m S) S.powerset (selected m S)
      (fun f => (DetRankExpansion.chosenMatrix m B w u v f).det)
      (fun f _ => Finset.mem_powerset.mpr (selected_subset m S f)))

/-- The grouping identity for the actual frozen pencil and an arbitrary
finite set of selected poles. The complementary residual is exact. -/
theorem actual_determinant_grouped (n : ℕ) (S : Finset ℕ) :
    Family.delta n =
      ∑ T ∈ S.powerset, ∑ f ∈ poleChoices (6*n) S T,
        (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n S)
          (HighRankOne.poleWeight n)
          (fun a i => HighRankOne.poleVector a i)
          (fun a i => HighRankOne.poleVector a i) f).det := by
  have h := determinant_grouped (6*n) (DetRankExpansion.actualResidual n S) S
    (HighRankOne.poleWeight n)
    (fun a i => HighRankOne.poleVector a i)
    (fun a i => HighRankOne.poleVector a i)
  rw [DetRankExpansion.actual_sumMatrix_eq_pencil] at h
  exact h

/-- Once each complete pole-set group has the requested depth, the actual
determinant has that depth. Establishing group depths remains a hypothesis. -/
theorem actual_depth_of_group_depth (n p : ℕ) [Fact p.Prime]
    (S : Finset ℕ) (b : ℚ)
    (hgroup : ∀ T ∈ S.powerset,
      Apery.GV p (∑ f ∈ poleChoices (6*n) S T,
        (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n S)
          (HighRankOne.poleWeight n)
          (fun a i => HighRankOne.poleVector a i)
          (fun a i => HighRankOne.poleVector a i) f).det) b) :
    Apery.GV p (Family.delta n) b := by
  rw [actual_determinant_grouped n S]
  apply Apery.GV.sum
  intro T hT
  exact hgroup T hT

end
end KTheta.HighPoleGrouping
