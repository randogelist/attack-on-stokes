import MonsterTheorem.Core

/-!
# Circuit and sharpness consequences of MONSTER_THEOREM

The exact public polynomial lower bound and its finite-field proof now live in
`MonsterTheorem.Core`. This module contains the attaining polynomial, expression
circuit model, sharpness theorem, total-depth consequence, and partial-success
bound.

The separation does not change any declaration name or theorem statement.
Prepared source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem

/-- The nonconstant iterate attains the exact minimum degree. -/
theorem optimal_polynomial {K : Type*} [Field K] {k n : ℕ} (hnk : n ≤ k) :
    ∃ F : K[X], F.natDegree = 2 ^ (k - n) ∧
      (∀ x : K, traceIter x k = 0 → traceIter (F.eval x) n = 0) := by
  refine ⟨traceIter (X : K[X]) (k - n), degree_seedPolynomial _, ?_⟩
  intro x hx
  rw [eval_traceIter, Polynomial.eval_X, ← traceIter_add,
    show k - n + n = k by omega]
  exact hx

/-- Expression syntax models arithmetic circuit unfolding. Depth measures
multiplications on the longest path; it does not double-count DAG sharing.
Any straight-line circuit with s multiplication gates has depth ≤ s. -/
inductive Circuit (K : Type*) where
  | input : Circuit K
  | constant : K → Circuit K
  | add : Circuit K → Circuit K → Circuit K
  | sub : Circuit K → Circuit K → Circuit K
  | mul : Circuit K → Circuit K → Circuit K

namespace Circuit

def polynomial {K : Type*} [Field K] : Circuit K → K[X]
  | input => X
  | constant a => C a
  | add a b => polynomial a + polynomial b
  | sub a b => polynomial a - polynomial b
  | mul a b => polynomial a * polynomial b

def mulDepth {K : Type*} : Circuit K → ℕ
  | input => 0
  | constant _ => 0
  | add a b => max (mulDepth a) (mulDepth b)
  | sub a b => max (mulDepth a) (mulDepth b)
  | mul a b => max (mulDepth a) (mulDepth b) + 1

private theorem pow_mono {a b : ℕ} (h : a ≤ b) :
    (2 : ℕ) ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

theorem degree_le {K : Type*} [Field K] (c : Circuit K) :
    c.polynomial.natDegree ≤ 2 ^ c.mulDepth := by
  induction c with
  | input => simp [polynomial, mulDepth]
  | constant a => simp [polynomial, mulDepth]
  | add a b ha hb =>
    change (a.polynomial + b.polynomial).natDegree ≤ 2 ^ max a.mulDepth b.mulDepth
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (ha.trans (pow_mono (le_max_left _ _)))
        (hb.trans (pow_mono (le_max_right _ _))))
  | sub a b ha hb =>
    change (a.polynomial - b.polynomial).natDegree ≤ 2 ^ max a.mulDepth b.mulDepth
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (ha.trans (pow_mono (le_max_left _ _)))
        (hb.trans (pow_mono (le_max_right _ _))))
  | mul a b ha hb =>
    change (a.polynomial * b.polynomial).natDegree ≤ 2 ^ (max a.mulDepth b.mulDepth + 1)
    have h1 := ha.trans (pow_mono (le_max_left a.mulDepth b.mulDepth))
    have h2 := hb.trans (pow_mono (le_max_right a.mulDepth b.mulDepth))
    have h3 := Polynomial.natDegree_mul_le (p := a.polynomial) (q := b.polynomial)
    rw [Nat.pow_succ]
    omega

/-- Repeated squaring is represented with equal subexpressions, so this
has depth k and can be evaluated with k multiplications using sharing. -/
def iterate {K : Type*} [Field K] : ℕ → Circuit K
  | 0 => input
  | k + 1 => sub (mul (iterate k) (iterate k)) (constant 2)

theorem iterate_depth {K : Type*} [Field K] (k : ℕ) :
    (iterate (K := K) k).mulDepth = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, mulDepth, ih]

theorem iterate_polynomial {K : Type*} [Field K] (k : ℕ) :
    (iterate (K := K) k).polynomial = traceIter (X : K[X]) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, polynomial, traceIter, ih, pow_two, Polynomial.C_ofNat]

end Circuit

theorem MONSTER_THEOREM_CIRCUIT {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p))) (hF : 0 < c.polynomial.natDegree)
    (hmap : ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
      traceIter (c.polynomial.eval x) (r - 2) = 0) :
    p - r ≤ c.mulDepth := by
  have h := (MONSTER_THEOREM h3 hr hrp c.polynomial hF hmap).trans c.degree_le
  by_contra! hlt
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)) h

/-- Sharpness and lower bound in one statement, in multiplication depth. -/
theorem MONSTER_THEOREM_SHARP {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    (∀ c : Circuit (ZMod (mersenne p)), 0 < c.polynomial.natDegree →
      (∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
        traceIter (c.polynomial.eval x) (r - 2) = 0) →
      p - r ≤ c.mulDepth) ∧
    (∃ c : Circuit (ZMod (mersenne p)),
      c.mulDepth = p - r ∧ 0 < c.polynomial.natDegree ∧
      ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
        traceIter (c.polynomial.eval x) (r - 2) = 0) := by
  refine ⟨fun c hF hmap => MONSTER_THEOREM_CIRCUIT h3 hr hrp c hF hmap, ?_⟩
  refine ⟨Circuit.iterate (p - r), Circuit.iterate_depth _, ?_, ?_⟩
  · rw [Circuit.iterate_polynomial, degree_seedPolynomial]
    positivity
  · intro x hx
    rw [Circuit.iterate_polynomial, eval_traceIter, Polynomial.eval_X,
      ← traceIter_add, show p - r + (r - 2) = p - 2 by omega]
    exact hx

/-- Quantitative version: any finite set of successful inputs of a
positive-degree polynomial circuit is bounded by the combined depth. -/
theorem partial_circuit_bound {K : Type*} [Field K]
    (c : Circuit K) (hF : 0 < c.polynomial.natDegree)
    (n : ℕ) (S : Finset K)
    (hS : ∀ x ∈ S, traceIter (c.polynomial.eval x) n = 0) :
    S.card ≤ 2 ^ (n + c.mulDepth) := by
  calc
    S.card ≤ 2 ^ n * c.polynomial.natDegree :=
      card_successful_inputs_le c.polynomial hF n S hS
    _ ≤ 2 ^ n * 2 ^ c.mulDepth :=
      Nat.mul_le_mul_left _ (Circuit.degree_le c)
    _ = 2 ^ (n + c.mulDepth) := (pow_add 2 n c.mulDepth).symm

/-- The combined conversion and verification depth cannot improve on
p-2 for the universal positive-degree polynomial conversion model. -/
theorem MONSTER_THEOREM_TOTAL_DEPTH {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p))) (hF : 0 < c.polynomial.natDegree)
    (hmap : ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
      traceIter (c.polynomial.eval x) (r - 2) = 0) :
    p - 2 ≤ c.mulDepth + (r - 2) := by
  have h := MONSTER_THEOREM_CIRCUIT h3 hr hrp c hF hmap
  omega

/-- If the circuit saves b multiplication layers relative to p-r,
then its number of successful full-depth seeds, multiplied by 2^b,
cannot exceed the full seed count. This does not assume randomness. -/
theorem MONSTER_THEOREM_PARTIAL_CIRCUIT {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p))) (hF : 0 < c.polynomial.natDegree)
    (S : Finset (ZMod (mersenne p)))
    (hS : ∀ x ∈ S, traceIter (c.polynomial.eval x) (r - 2) = 0)
    (hd : c.mulDepth ≤ p - r) :
    S.card * 2 ^ (p - r - c.mulDepth) ≤
      (seedSet (ZMod (mersenne p)) (p - 2)).card := by
  rw [mersenne_seedSet_card h3 (by omega : 2 ≤ p) le_rfl]
  calc
    S.card * 2 ^ (p - r - c.mulDepth) ≤
        2 ^ (r - 2 + c.mulDepth) * 2 ^ (p - r - c.mulDepth) :=
      Nat.mul_le_mul_right _ (partial_circuit_bound c hF (r - 2) S hS)
    _ = 2 ^ (p - 2) := by
      rw [← pow_add]
      congr 1
      omega

end MonsterTheorem
