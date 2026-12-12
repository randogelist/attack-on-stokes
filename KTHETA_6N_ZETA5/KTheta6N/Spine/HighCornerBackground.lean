import KTheta6N.Spine.HighIsolatedBackground
import KTheta6N.Spine.HighDetSquare
import KTheta6N.Spine.KThetaHighRankOne

/-!
# The actual quotient plus isolated low-pole background

The exceptional quotient rows are multiplied by p. The isolated low-pole
collection's geometry is still an explicit hypothesis. This module does not
prove its global classification, the number of exceptional rows, the
full determinant budget, or any top-level high-prime coefficient theorem.
All declarations are candidates for external Lean compilation and audit.
-/

namespace KTheta.HighCornerBackground
open Polynomial Finset Filter
open scoped BigOperators
noncomputable section

/-- The frozen cutoff used by the actual quotient-row bound. -/
def rowFactor (n p : ℕ) (i : Fin (6*n)) : ℚ :=
  if i.val + 3*n + 2 < 2*p then 1 else p

/-- The quotient matrix plus the actual pole matrices from an explicitly
isolated finite collection of low poles. -/
def lowBackground (n : ℕ) (S : Finset ℕ) :
    Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X] :=
  HighRankOne.quotientMatrix n + ∑ a ∈ S, HighRankOne.poleMatrix n a

/-- Every row factor is integral, including both branches of the cutoff. -/
theorem rowFactor_integral (n p : ℕ) [Fact p.Prime] (i : Fin (6*n)) :
    Apery.VG p (rowFactor n p i) 0 := by
  unfold rowFactor
  split_ifs
  · simpa using (Apery.VG.natCast (p := p) 1)
  · simpa using (Apery.VG.natCast (p := p) p)

/-- The actual quotient entry becomes integral after applying its precise
row cutoff. No determinant or corner cardinality is asserted here. -/
theorem scaled_quotient_integral (n p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (i j : Fin (6*n)) :
    Apery.GV p
      (C (rowFactor n p i) * (HighRankOne.quotientMatrix n) i j) 0 := by
  by_cases hi : i.val + 3*n + 2 < 2*p
  · have h := HighQuotientMoments.quotient_row_integral n p hp i j hi
    have hq : Apery.GV p ((HighRankOne.quotientMatrix n) i j) 0 := by
      simpa only [HighRankOne.quotientMatrix, Matrix.of_apply] using Apery.GV.C h
    simpa only [rowFactor, if_pos hi, map_one, one_mul] using hq
  · have h := HighQuotientMoments.quotientMoment_mul_prime_integral n p
      (i.val+j.val) hp
    have hq : Apery.GV p
        (C ((p : ℚ) * Family.polyMoment (Family.quotient n (i.val+j.val)))) 0 :=
      Apery.GV.C h
    simpa only [rowFactor, if_neg hi, HighRankOne.quotientMatrix, Matrix.of_apply,
      Polynomial.C_mul] using hq

/-- Entrywise, the finite sum of actual rank-one pole matrices is the actual
finite sum of their affine pole moments. -/
theorem poleMatrix_sum_entry (n : ℕ) (S : Finset ℕ) (i j : Fin (6*n)) :
    (∑ a ∈ S, HighRankOne.poleMatrix n a) i j =
      ∑ a ∈ S, TailPoleSum.poleTerm n a (i.val+j.val) := by
  classical
  have hsum (s : Finset ℕ) :
      (∑ a ∈ s, HighRankOne.poleMatrix n a) i j =
        ∑ a ∈ s, HighRankOne.poleMatrix n a i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro a ha
  exact HighRankOne.poleMatrix_entry n a i j

/-- The actual isolated pole matrix sum is entrywise integral, given the
explicit isolated-low-set geometry. -/
theorem isolated_poleMatrix_sum_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (S : Finset ℕ)
    (hS : HighIsolatedBackground.IsolatedLowSet n p S)
    (i j : Fin (6*n)) :
    Apery.GV p ((∑ a ∈ S, HighRankOne.poleMatrix n a) i j) 0 := by
  rw [poleMatrix_sum_entry]
  exact HighIsolatedBackground.isolated_low_sum_integral n p (i.val+j.val) hn hp S hS

/-- After the exact quotient-row clearing, the actual quotient plus isolated
low-pole background is integral entrywise. The hypotheses do not classify the
entire low-only set; that remains a separate finite-geometric obligation. -/
theorem scaled_lowBackground_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (S : Finset ℕ)
    (hS : HighIsolatedBackground.IsolatedLowSet n p S)
    (i j : Fin (6*n)) :
    Apery.GV p (C (rowFactor n p i) * (lowBackground n S) i j) 0 := by
  have hp3 : 3 < p := by omega
  have hq := scaled_quotient_integral n p hp3 i j
  have hs := isolated_poleMatrix_sum_integral n p hn hp S hS i j
  have hr := rowFactor_integral n p i
  have ht : Apery.GV p
      (C (rowFactor n p i) * (∑ a ∈ S, HighRankOne.poleMatrix n a) i j) 0 := by
    simpa only [zero_add] using (Apery.GV.C_mul hr hs)
  unfold lowBackground
  simp only [Matrix.add_apply, mul_add]
  simpa only [zero_add] using hq.add ht

end
end KTheta.HighCornerBackground
