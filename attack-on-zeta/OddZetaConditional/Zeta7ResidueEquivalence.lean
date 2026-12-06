import OddZetaConditional.Zeta7DirectCofinal
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# Zeta(7): exact cofinal residue equivalence

The new direction is irrationality -> cofinal square-index residue
success. It is proved by eventual factorial locking. In fact, a failed
tail with a compatible explicit phase error threshold L forces a
rational representation with denominator L!.

The generic factorial lock lemmas are copied/adapted from
attack-on-zeta-odd/ZetaOddSoftMaster.lean at
c2281ec7c2053a5b648cce4d11bccd04a2af9f7e. The second lemma retains its
explicit rational representation instead of merely negating irrationality.
The direct receiver and finite residue predicate are unchanged.

This is PREPARED_SOURCE. It depends on the separately submitted
Zeta7DirectCofinal module. No new custom axiom or sorry is introduced.
An equivalence does not supply an inhabitant of the cofinal condition.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta7ResidueEquivalence

open Zeta7DirectCofinal

theorem factorialLockStep (x : ℝ) (b : ℕ → ℤ) (k : ℕ)
    (h₀ : ((k : ℝ) + 1) * |(k.factorial : ℝ) * x - (b k : ℝ)| ≤ (3 / 8 : ℝ))
    (h₁ : (((k + 1 : ℕ) : ℝ) + 1) *
      |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| ≤ (3 / 8 : ℝ)) :
    b (k + 1) = ((k + 1 : ℕ) : ℤ) * b k := by
  have ha : |((k : ℝ) + 1) * ((k.factorial : ℝ) * x - (b k : ℝ))| ≤
      (3 / 8 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    exact h₀
  have hb : |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| ≤
      (3 / 8 : ℝ) := by
    calc
      _ = 1 * |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| := by ring
      _ ≤ (((k + 1 : ℕ) : ℝ) + 1) *
          |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| := by
        have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hscale : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by linarith
        exact mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
      _ ≤ _ := h₁
  let d : ℤ := b (k + 1) - ((k + 1 : ℕ) : ℤ) * b k
  have hd : (d : ℝ) =
      ((k : ℝ) + 1) * ((k.factorial : ℝ) * x - (b k : ℝ)) -
      (((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)) := by
    dsimp [d]
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hla := (abs_le.mp ha).1
  have hua := (abs_le.mp ha).2
  have hlb := (abs_le.mp hb).1
  have hub := (abs_le.mp hb).2
  have hlo : (-1 : ℝ) < (d : ℝ) := by linarith
  have hhi : (d : ℝ) < 1 := by linarith
  have hli : (-1 : ℤ) < d := by exact_mod_cast hlo
  have hri : d < (1 : ℤ) := by exact_mod_cast hhi
  have hd0 : d = 0 := by omega
  exact sub_eq_zero.mp hd0

/-- Eventual factorial locking identifies the actual denominator,
rather than only giving a negated irrationality proposition. -/
theorem factorialRational_of_eventualNear
    (x : ℝ) (N : ℕ) (b : ℕ → ℤ)
    (h : ∀ k : ℕ, N ≤ k →
      ((k : ℝ) + 1) * |(k.factorial : ℝ) * x - (b k : ℝ)| ≤ (3 / 8 : ℝ)) :
    x = (b N : ℝ) / (N.factorial : ℝ) := by
  let u : ℕ → ℝ := fun k => (b k : ℝ) / (k.factorial : ℝ)
  have hstep : ∀ k : ℕ, N ≤ k → u (k + 1) = u k := by
    intro k hk
    have hb := factorialLockStep x b k (h k hk) (h (k + 1) (by omega))
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hkpos : 0 < (k : ℝ) + 1 := by positivity
    dsimp [u]
    rw [hb, Nat.factorial_succ]
    push_cast
    field_simp [hf.ne', hkpos.ne'] <;> ring
  have hconst : ∀ j : ℕ, u (N + j) = u N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, hstep (N + j) (by omega), ih]
  have hconst' : ∀ k : ℕ, N ≤ k → u k = u N := by
    intro k hk
    have he : N + (k - N) = k := by omega
    simpa only [he] using hconst (k - N)
  have hbounded : ∀ k : ℕ, N ≤ k → ((k : ℝ) + 1) * |x - u N| ≤ (3 / 8 : ℝ) := by
    intro k hk
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast (Nat.one_le_of_lt (Nat.factorial_pos k))
    have he : (k.factorial : ℝ) * (x - u k) =
        (k.factorial : ℝ) * x - (b k : ℝ) := by
      dsimp [u]
      field_simp [hf.ne'] <;> ring
    have hu := h k hk
    rw [← he, abs_mul, abs_of_nonneg hf.le] at hu
    have hsmall : |x - u k| ≤ (k.factorial : ℝ) * |x - u k| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hf1 (abs_nonneg (x - u k))
    rw [← hconst' k hk]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans hu
  have hlim : x = u N := by
    by_contra hn
    have hd : 0 < |x - u N| := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / |x - u N|)
    let k := max N M
    have hNk : N ≤ k := le_max_left _ _
    have hMk : M ≤ k := le_max_right _ _
    have hcast : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMk
    have hlarge : (1 : ℝ) < (M : ℝ) * |x - u N| :=
      (div_lt_iff₀ hd).mp hM
    have hsmall := hbounded k hNk
    have hmono : (M : ℝ) * |x - u N| ≤ ((k : ℝ) + 1) * |x - u N| :=
      mul_le_mul_of_nonneg_right (by linarith) hd.le
    linarith
  exact hlim

/-- Elementary dyadic growth, independent of zeta. -/
private theorem succ_le_twoPow (k : ℕ) : k + 1 ≤ (2 : ℕ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

/-- At square indices, the dyadic lattice scale dominates factorial
recurrence's linear weight by a fixed margin. -/
private theorem squareOrder_bound (k : ℕ) (hk : 2 ≤ k) :
    4 * (k + 1) ≤ determinantOrder (k * k) := by
  have hh : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk
  have he : k + 2 ≤ k * k := by omega
  unfold determinantOrder
  calc
    _ ≤ 4 * (2 : ℕ) ^ k := Nat.mul_le_mul_left 4 (succ_le_twoPow k)
    _ = (2 : ℕ) ^ (k + 2) := by
      norm_num [pow_add, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he

/-- A failed lattice test and the phase error together have weighted
error <=1/4, stronger than the 3/8 needed for factorial locking. -/
theorem squareWeightThreshold (k : ℕ) (hk : 2 ≤ k) :
    ((k : ℝ) + 1) *
      (1 / (residueScale (k * k) : ℝ) +
       1 / (residueScale (k * k) : ℝ)) ≤ (1 / 4 : ℝ) := by
  have hN : 4 * ((k : ℝ) + 1) ≤ (determinantOrder (k * k) : ℝ) := by
    exact_mod_cast squareOrder_bound k hk
  have hD : 0 < (residueScale (k * k) : ℝ) := by
    exact_mod_cast residueScale_pos (k * k)
  have heq : (residueScale (k * k) : ℝ) =
      2 * (determinantOrder (k * k) : ℝ) := by
    simp [residueScale]
  have hnum : ((k : ℝ) + 1) * 2 ≤
      (1 / 4 : ℝ) * (residueScale (k * k) : ℝ) := by
    rw [heq]
    linarith only [hN]
  calc
    _ = (((k : ℝ) + 1) * 2) / (residueScale (k * k) : ℝ) := by ring
    _ ≤ _ := (div_le_iff₀ hD).2 hnum

/-- An explicit eventual phase threshold, with the same phase P.
It is obtained from the PhaseData.phaseError field at epsilon=1/2. -/
def HalfPhaseTail (P : PhaseData 3) (L : ℕ) : Prop :=
  ∀ m : ℕ, L ≤ m →
    |phase P.numerator P.modulus m -
      (clearingScale m : ℝ) * oddZeta 3| ≤
      Real.rpow (P.modulus m : ℝ) (-1 + (1 / 2 : ℝ))

theorem exists_halfPhaseTail (P : PhaseData 3) :
    ∃ L : ℕ, HalfPhaseTail P L :=
  P.phaseError (1 / 2 : ℝ) (by norm_num)

/-- A tail of failed square-index tests forces a rational with an
explicit factorial denominator, once its phase threshold is valid. -/
theorem ZETA7_RATIONAL_OF_SQUARE_TAIL_FAILURE
    (P : PhaseData 3) (L : ℕ) (hL : 2 ≤ L)
    (Hphase : HalfPhaseTail P L)
    (Hfail : ∀ k : ℕ, L ≤ k →
      residueCheck (P.numerator (k * k)) (P.modulus (k * k))
        (k * k) ≠ true) :
    ∃ b : ℤ, oddZeta 3 = (b : ℝ) / (L.factorial : ℝ) := by
  classical
  have hAll : ∀ k : ℕ, ∃ b : ℤ, L ≤ k →
      ((k : ℝ) + 1) *
        |(k.factorial : ℝ) * oddZeta 3 - (b : ℝ)| ≤ (3 / 8 : ℝ) := by
    intro k
    by_cases hk : L ≤ k
    · have hk2 : 2 ≤ k := hL.trans hk
      have hk1 : 1 ≤ k := by omega
      have hksq : k ≤ k * k := by
        simpa only [Nat.mul_one] using (Nat.mul_le_mul_left k hk1)
      let m : ℕ := k * k
      have hmL : L ≤ m := hk.trans hksq
      have hm1 : 1 ≤ m := hk1.trans hksq
      have hclear : clearingScale m = k.factorial := by
        simp [m, clearingScale, Nat.sqrt_eq]
      have hErr := (Hphase m hmL).trans
        (rational_error_lt_residueThreshold P m hm1).le
      rw [hclear] at hErr
      have hnot : ¬ LatticeSeparated (P.numerator m) (P.modulus m) m := by
        intro hs
        exact Hfail k hk
          ((RESIDUE_CHECK_IFF_LATTICE_SEPARATION
            (P.numerator m) (P.modulus m) m (P.prime m).pos).2 hs)
      unfold LatticeSeparated at hnot
      push_neg at hnot
      obtain ⟨b, hb⟩ := hnot
      change |phase P.numerator P.modulus m - (b : ℝ)| <
        1 / (residueScale m : ℝ) at hb
      have htri := abs_sub_le ((k.factorial : ℝ) * oddZeta 3)
        (phase P.numerator P.modulus m) (b : ℝ)
      rw [abs_sub_comm ((k.factorial : ℝ) * oddZeta 3)
        (phase P.numerator P.modulus m)] at htri
      have hsum : |(k.factorial : ℝ) * oddZeta 3 - (b : ℝ)| ≤
          1 / (residueScale m : ℝ) + 1 / (residueScale m : ℝ) :=
        htri.trans (add_le_add hErr hb.le)
      have hw := mul_le_mul_of_nonneg_left hsum
        (by positivity : 0 ≤ (k : ℝ) + 1)
      have hsmall := hw.trans (squareWeightThreshold k hk2)
      exact ⟨b, fun _ => hsmall.trans (by norm_num)⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose b hb using hAll
  exact ⟨b L, factorialRational_of_eventualNear (oddZeta 3) L b hb⟩

/-- The arithmetic success condition on the square-index subsequence. -/
def CofinalSquareResidueCheck (P : PhaseData 3) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    residueCheck (P.numerator (k * k)) (P.modulus (k * k))
      (k * k) = true

theorem cofinalResidue_of_square (P : PhaseData 3)
    (H : CofinalSquareResidueCheck P) : CofinalResidueCheck P := by
  intro N
  obtain ⟨k, hk, hs⟩ := H (max N 1)
  have hkN : N ≤ k := (le_max_left N 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
  have hksq : k ≤ k * k := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left k hk1)
  exact ⟨k * k, hkN.trans hksq, hs⟩

/-- The genuine converse. It needs no new conjectural input; it is
an implication from irrationality, not a proof of irrationality. -/
theorem cofinalSquare_of_irrational (P : PhaseData 3)
    (I : Irrational (oddZeta 3)) : CofinalSquareResidueCheck P := by
  classical
  by_contra H
  have htail : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      residueCheck (P.numerator (k * k)) (P.modulus (k * k))
        (k * k) ≠ true := by
    by_contra h
    apply H
    intro N
    by_contra hnone
    apply h
    exact ⟨N, fun k hk hs => hnone ⟨k, hk, hs⟩⟩
  obtain ⟨N, hN⟩ := htail
  obtain ⟨M, hM⟩ := exists_halfPhaseTail P
  let L : ℕ := max 2 (max N M)
  have hL : 2 ≤ L := le_max_left 2 (max N M)
  have hNL : N ≤ L := (le_max_left N M).trans (le_max_right 2 (max N M))
  have hML : M ≤ L := (le_max_right N M).trans (le_max_right 2 (max N M))
  have hphase : HalfPhaseTail P L := by
    intro m hm
    exact hM m (hML.trans hm)
  have hfail : ∀ k : ℕ, L ≤ k →
      residueCheck (P.numerator (k * k)) (P.modulus (k * k))
        (k * k) ≠ true := fun k hk => hN k (hNL.trans hk)
  obtain ⟨b, hb⟩ := ZETA7_RATIONAL_OF_SQUARE_TAIL_FAILURE P L hL hphase hfail
  have hden : (L.factorial : ℤ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero L
  apply (irrational_iff_ne_rational (oddZeta 3)).mp I b
    (L.factorial : ℤ) hden
  simpa only [Int.cast_natCast] using hb

theorem ZETA7_RESIDUE_COFINAL_IFF (P : PhaseData 3) :
    CofinalResidueCheck P ↔ Irrational (oddZeta 3) :=
  ⟨ZETA7_IRRATIONAL_OF_COFINAL_RESIDUE P,
    fun I => cofinalResidue_of_square P (cofinalSquare_of_irrational P I)⟩

theorem ZETA7_SQUARE_RESIDUE_COFINAL_IFF (P : PhaseData 3) :
    CofinalSquareResidueCheck P ↔ Irrational (oddZeta 3) :=
  ⟨fun H => ZETA7_IRRATIONAL_OF_COFINAL_RESIDUE P (cofinalResidue_of_square P H),
    cofinalSquare_of_irrational P⟩

theorem ZETA7_RESIDUE_COFINAL_IFF_SQUARE (P : PhaseData 3) :
    CofinalResidueCheck P ↔ CofinalSquareResidueCheck P :=
  (ZETA7_RESIDUE_COFINAL_IFF P).trans
    (ZETA7_SQUARE_RESIDUE_COFINAL_IFF P).symm

/-- Under PhaseData, changing the allowable prime/rounding choices
cannot change the cofinal truth value. No choice makes an invalid
certificate valid merely by changing its coordinates. -/
theorem ZETA7_RESIDUE_COFINAL_PHASE_INVARIANCE (P Q : PhaseData 3) :
    CofinalResidueCheck P ↔ CofinalResidueCheck Q :=
  (ZETA7_RESIDUE_COFINAL_IFF P).trans (ZETA7_RESIDUE_COFINAL_IFF Q).symm

end AttackOnZeta.Zeta7ResidueEquivalence
