import FrontierArchive.Deployment.CrownEncoding
import FrontierArchive.Deployment.SuperdyadicWitness

/-
CROWN inside the existing finite-certificate algebra.

The checker and its parameter space are unchanged. A CROWN macro is a
derived consequence of its finite inequalities. The numerical row identity
is proved independently from T, then attached to the same encoded words.
The last two theorems place these words inside the existing tower blocks.
-/

namespace CollatzFiniteWitness

/-- Every accepted finite witness controls all CROWN macros in every context. -/
theorem CROWN_MATRIX_MACRO {d : Nat} (W : Witness d)
    (hW : check W = true) (p : Word) (a b : Nat) (x : Vec (d + 1)) :
    EvalDrop W x (crownWord p a b) (crownWord p 0 (a + b)) a :=
  crown_macro W (check_sound W hW) a b p x

/-- The original natural-valued ranking loses at least a across this macro. -/
theorem CROWN_RANK_MARGIN {d : Nat} (W : Witness d)
    (hW : check W = true) (p : Word) (a b : Nat) :
    (toRanking W (check_sound W hW)).rank (crownWord p 0 (a + b)) + a ≤
      (toRanking W (check_sound W hW)).rank (crownWord p a b) :=
  crown_macro_margin W (check_sound W hW) a b p (fun _ => 0)

/-- Exact row formula including the last odd shortcut step. -/
theorem CROWN_ROW_IDENTITY (q A b : Nat) (hq : 0 < q) (hA : 1 ≤ A) :
    iterate T A (q * 2 ^ A * 3 ^ b - 1) = q * 3 ^ (A + b) - 1 := by
  have hheight : A - 1 + 1 = A := by omega
  have hsum : A - 1 + b + 1 = A + b := by omega
  simpa only [hheight, hsum] using
    (crown_row_after_boundary q (A - 1) b hq)

/-- A finite power-of-two factorization specifies the subsequent row exit. -/
theorem CROWN_FACTORED_EXIT (q A b h m : Nat)
    (hq : 0 < q) (hA : 1 ≤ A)
    (hf : q * 3 ^ (A + b) - 1 = 2 ^ h * m) :
    iterate T (A + h) (q * 2 ^ A * 3 ^ b - 1) = m := by
  rw [crown_iterate_add, CROWN_ROW_IDENTITY q A b hq hA, hf, iterate_halving]

/-- A superdyadic block bounds both the remaining macro rank and its margin. -/
theorem CROWN_SUPERDYADIC_RANK_BUDGET {d : Nat}
    (W : Witness d) (hW : check W = true)
    (X : Nat → Nat) (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : Nat) (u : Binary) (a b : Nat)
    (hn : InSuperdyadicBlock X j (crownNumber (binaryValue u) a b)) :
    (toRanking W (check_sound W hW)).rank
        (crownWord (binaryWord u) 0 (a + b)) + a ≤
      envelope W (X j + 2) := by
  have hpow : crownNumber (binaryValue u) a b < 2 ^ X j := by
    have htop := hn.2
    rw [hrec j] at htop
    exact htop
  have hlen := crownWord_length_le_of_value_lt_pow u a b (X j) hpow
  have hbound := word_rank_bound_of_length_le W
    (crownWord (binaryWord u) a b) hlen
  have hmacro := crown_macro_margin W (check_sound W hW) a b
    (binaryWord u) (fun _ => 0)
  change W.evalWord (crownWord (binaryWord u) 0 (a + b)) (fun _ => 0) 0 + a ≤ _
  exact Nat.le_trans hmacro hbound

/-- The same certificate supplies the ordinary Collatz time bound for row starts. -/
theorem CROWN_SUPERDYADIC_TIME_BOUND {d : Nat}
    (W : Witness d) (hW : check W = true)
    (X : Nat → Nat) (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : Nat) (u : Binary) (a b : Nat)
    (hn : InSuperdyadicBlock X j (crownNumber (binaryValue u) a b)) :
    ∃ k : Nat, k ≤ 2 * blockTimeBudget W X j ∧
      iterate C k (crownNumber (binaryValue u) a b) = 1 :=
  SUPERDYADIC_STANDARD_TIME_BOUND W hW X hX0 hrec j
    (crownNumber (binaryValue u) a b) hn

end CollatzFiniteWitness

#print CollatzFiniteWitness.crownWord
#print CollatzFiniteWitness.crownNumber
#check CollatzFiniteWitness.CROWN_MATRIX_MACRO
#check CollatzFiniteWitness.CROWN_RANK_MARGIN
#check CollatzFiniteWitness.CROWN_ROW_IDENTITY
#check CollatzFiniteWitness.CROWN_FACTORED_EXIT
#check CollatzFiniteWitness.CROWN_SUPERDYADIC_RANK_BUDGET
#check CollatzFiniteWitness.CROWN_SUPERDYADIC_TIME_BOUND
#print axioms CollatzFiniteWitness.CROWN_MATRIX_MACRO
#print axioms CollatzFiniteWitness.CROWN_RANK_MARGIN
#print axioms CollatzFiniteWitness.CROWN_ROW_IDENTITY
#print axioms CollatzFiniteWitness.CROWN_FACTORED_EXIT
#print axioms CollatzFiniteWitness.CROWN_SUPERDYADIC_RANK_BUDGET
#print axioms CollatzFiniteWitness.CROWN_SUPERDYADIC_TIME_BOUND
