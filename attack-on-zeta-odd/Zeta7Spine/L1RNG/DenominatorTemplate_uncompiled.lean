import Zeta7Spine.L1RNG.MatrixSieve_uncompiled

/-!
E06. Exact local denominator certificate for the canonical determinant.
The finite coefficient cap is equivalent to the actual local cost cap.
A proposed rank budget becomes a theorem only after a proof of this cap
(or an exact clearing certificate) has been supplied.
Prepared B-Tier source; uncompiled.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.L1RNG.DenominatorTemplate

theorem lcm_factorization_le (I : Finset ℕ) (f : ℕ → ℕ)
    (p B : ℕ) (hn : ∀ i ∈ I, f i ≠ 0)
    (h : ∀ i ∈ I, (f i).factorization p ≤ B) :
    (I.lcm f).factorization p ≤ B := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have hnI : ∀ j ∈ I, f j ≠ 0 := fun j hj =>
      hn j (Finset.mem_insert_of_mem hj)
    have hcI : ∀ j ∈ I, (f j).factorization p ≤ B := fun j hj =>
      h j (Finset.mem_insert_of_mem hj)
    have hni : f i ≠ 0 := hn i (Finset.mem_insert_self i I)
    have hci : (f i).factorization p ≤ B :=
      h i (Finset.mem_insert_self i I)
    have hnL : I.lcm f ≠ 0 := Finset.lcm_ne_zero_iff.mpr hnI
    rw [Finset.lcm_insert]
    change ((f i).lcm (I.lcm f)).factorization p ≤ B
    rw [Nat.factorization_lcm hni hnL, Finsupp.sup_apply]
    exact sup_le hci (ih hnI hcI)

/-- The exact prime exponent of the canonical LCM is controlled precisely
when all its finite coefficient denominators are controlled. -/
theorem canonical_cost_le_iff (P : ℚ[X]) (p B : ℕ) :
    (CanonicalNormalization.denominator P).factorization p ≤ B ↔
      ∀ i ∈ P.support, (P.coeff i).den.factorization p ≤ B := by
  constructor
  · intro h i hi
    have hdiv := CanonicalNormalization.coefficient_den_dvd P i
    have hle := (Nat.factorization_le_iff_dvd
      (P.coeff i).den_ne_zero
      (CanonicalNormalization.denominator_pos P).ne').mpr hdiv
    exact (hle p).trans h
  · intro h
    unfold CanonicalNormalization.denominator
    exact lcm_factorization_le P.support (fun i => (P.coeff i).den)
      p B (fun i _ => (P.coeff i).den_ne_zero) h

/-- Finite test on the actual normalized determinant, not on matrix
entries before taking the determinant. -/
theorem actual_cost_le_iff (F : MomentFamily) (k p B : ℕ) :
    F.cost k p ≤ B ↔
      ∀ i ∈ (F.normalized k).support,
        ((F.normalized k).coeff i).den.factorization p ≤ B :=
  canonical_cost_le_iff (F.normalized k) p B

/-- An exact integer-polynomial clearing identity provides an alternative
certificate. The multiplier need not be the canonical LCM. -/
theorem actual_cost_le_of_clearer (F : MomentFamily) (k p B d : ℕ)
    (Q : ℤ[X]) (hd : 0 < d)
    (hclear : Q.map (Int.castRingHom ℚ) = C (d : ℚ) * F.normalized k)
    (hbudget : d.factorization p ≤ B) : F.cost k p ≤ B := by
  have hdiv := CanonicalNormalization.denominator_dvd_of_map_eq
    (F.normalized k) d Q hd hclear
  have hle := (Nat.factorization_le_iff_dvd
    (F.denominator_pos k).ne' hd.ne').mpr hdiv
  exact (hle p).trans hbudget

/-- A proof-producing matrix template may output an integral pencil.
Its determinant is the clearing polynomial; the equality binds that
determinant to the exact normalized moment pencil. -/
structure IntegralPencil (F : MomentFamily) (k p B : ℕ) where
  size : ℕ
  matrix : Matrix (Fin size) (Fin size) ℤ[X]
  clearer : ℕ
  clearer_pos : 0 < clearer
  determinant_identity :
    matrix.det.map (Int.castRingHom ℚ) =
      C (clearer : ℚ) * F.normalized k
  local_budget : clearer.factorization p ≤ B

theorem IntegralPencil.sound {F : MomentFamily} {k p B : ℕ}
    (c : IntegralPencil F k p B) : F.cost k p ≤ B :=
  actual_cost_le_of_clearer F k p B c.clearer c.matrix.det
    c.clearer_pos c.determinant_identity c.local_budget

end Zeta7Spine.L1RNG.DenominatorTemplate
