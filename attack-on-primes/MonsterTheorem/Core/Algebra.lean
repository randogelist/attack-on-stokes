import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Algebraic core of MONSTER_THEOREM

This module contains the trace-iterate algebra, polynomial degree identities,
seed-set definition, root-count upper bound, and reciprocal-pair trace formula.
The finite-field torus construction and the final public theorem are isolated in
later modules.

Declaration names are unchanged by this split. Prepared source is not a native
work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem

/-- Zero-based trace depth: `k` corresponds to the order `2^(k+2)`. -/
def traceIter {R : Type*} [Ring R] (c : R) : ℕ → R
  | 0 => c
  | k + 1 => traceIter c k ^ 2 - 2

theorem traceIter_add {R : Type*} [Ring R] (c : R) (i j : ℕ) :
    traceIter c (i + j) = traceIter (traceIter c i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun x : R => x ^ 2 - 2) ih

theorem map_traceIter {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (c : R) (k : ℕ) :
    f (traceIter c k) = traceIter (f c) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [traceIter, map_sub, map_pow, map_ofNat, ih]

theorem eval_traceIter {K : Type*} [Field K] (F : K[X]) (k : ℕ) (x : K) :
    (traceIter F k).eval x = traceIter (F.eval x) k := by
  exact map_traceIter (Polynomial.evalRingHom x) F k

theorem degree_traceIter {K : Type*} [Field K] (F : K[X]) (k : ℕ) :
    (traceIter F k).natDegree = 2 ^ k * F.natDegree := by
  induction k with
  | zero => simp [traceIter]
  | succ k ih =>
    rw [traceIter, show (2 : K[X]) = C (2 : K) from (Polynomial.C_ofNat 2).symm,
      Polynomial.natDegree_sub_C, Polynomial.natDegree_pow, ih, Nat.pow_succ]
    ring

theorem degree_seedPolynomial {K : Type*} [Field K] (k : ℕ) :
    (traceIter (X : K[X]) k).natDegree = 2 ^ k := by
  rw [degree_traceIter, Polynomial.natDegree_X, mul_one]

private theorem seedPolynomial_ne_zero {K : Type*} [Field K] (k : ℕ) :
    traceIter (X : K[X]) k ≠ 0 :=
  Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [degree_seedPolynomial]; positivity)

noncomputable def seedSet (K : Type*) [Field K] (k : ℕ) : Finset K := by
  classical
  exact (traceIter (X : K[X]) k).roots.toFinset

theorem mem_seedSet {K : Type*} [Field K] {k : ℕ} {x : K} :
    x ∈ seedSet K k ↔ traceIter x k = 0 := by
  classical
  unfold seedSet
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (seedPolynomial_ne_zero k)]
  change (traceIter (X : K[X]) k).eval x = 0 ↔ _
  rw [eval_traceIter, Polynomial.eval_X]

/-- At most the degree many successful inputs, even for partial conversion. -/
theorem card_successful_inputs_le {K : Type*} [Field K]
    (F : K[X]) (hF : 0 < F.natDegree) (k : ℕ) (S : Finset K)
    (hS : ∀ x ∈ S, traceIter (F.eval x) k = 0) :
    S.card ≤ 2 ^ k * F.natDegree := by
  classical
  have hn : traceIter F k ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [degree_traceIter]; positivity)
  have hs : S.val ⊆ (traceIter F k).roots := by
    intro x hx
    apply (Polynomial.mem_roots hn).mpr
    change (traceIter F k).eval x = 0
    rw [eval_traceIter]
    exact hS x (by simpa using hx)
  rw [← degree_traceIter F k]
  exact Polynomial.card_le_degree_of_subset_roots hs

theorem seedSet_card_upper {K : Type*} [Field K] (k : ℕ) :
    (seedSet K k).card ≤ 2 ^ k := by
  have h := card_successful_inputs_le (X : K[X]) (by simp) k (seedSet K k)
    (fun x hx => by simpa only [Polynomial.eval_X] using mem_seedSet.mp hx)
  simpa only [Polynomial.natDegree_X, mul_one] using h

/-- Reciprocal pairs turn the trace iterate into exponent doubling. -/
theorem traceIter_pair {K : Type*} [Field K] {u v : K}
    (huv : u * v = 1) (k : ℕ) :
    traceIter (u + v) k = u ^ (2 ^ k) + v ^ (2 ^ k) := by
  induction k with
  | zero => simp [traceIter]
  | succ k ih =>
    rw [traceIter, ih]
    have hm : u ^ (2 ^ k) * v ^ (2 ^ k) = 1 := by
      rw [← mul_pow, huv, one_pow]
    calc
      (u ^ (2 ^ k) + v ^ (2 ^ k)) ^ 2 - 2 =
          (u ^ (2 ^ k)) ^ 2 + (v ^ (2 ^ k)) ^ 2 +
            2 * (u ^ (2 ^ k) * v ^ (2 ^ k)) - 2 := by ring
      _ = (u ^ (2 ^ k)) ^ 2 + (v ^ (2 ^ k)) ^ 2 := by rw [hm]; ring
      _ = u ^ (2 ^ (k + 1)) + v ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, ← pow_mul, Nat.pow_succ]

end MonsterTheorem
