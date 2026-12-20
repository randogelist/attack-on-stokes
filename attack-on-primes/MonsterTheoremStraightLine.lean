import MonsterTheoremOptimality

/-!
# Shared straight-line multiplication-count optimality

`MonsterTheorem.Circuit` measures multiplication depth of an expression tree.
This module closes the separate gate-count claim with a register-based
straight-line program.  Earlier registers may be reused without duplicating
work.  Addition, subtraction, and constants are free in the selected metric;
`mul` and `squareSubTwo` each contribute exactly one multiplication.

The canonical program reuses its newest register and computes one trace step
per multiplication.  Thus it realizes `T_k(X)` with exactly `k`
multiplications.  Conversely, the degree of every register produced by a
program with `m` multiplications is at most `2^m`.  Combining this invariant
with `MonsterTheorem.MONSTER_THEOREM` gives the exact lower bound `p-r`.

No project research gate, selected-seed premise, free assembly map, or
factor-extrema receiver is consumed.  Prepared source is not native execution,
final certification, database admission, or binary publication.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem
namespace StraightLine

universe u

/-- A register-based arithmetic straight-line program.  Constructor indices
refer only to registers already present in `prior`.  Every constructor prepends
one new register.  `squareSubTwo` is the fused instruction `x*x-2`; it contains
one multiplication and free affine post-processing. -/
inductive Program (K : Type u) : ℕ → Type u
  | input : Program K 1
  | constant {n : ℕ} (prior : Program K n) (a : K) : Program K (n + 1)
  | add {n : ℕ} (prior : Program K n) (i j : Fin n) : Program K (n + 1)
  | sub {n : ℕ} (prior : Program K n) (i j : Fin n) : Program K (n + 1)
  | mul {n : ℕ} (prior : Program K n) (i j : Fin n) : Program K (n + 1)
  | squareSubTwo {n : ℕ} (prior : Program K n) (i : Fin n) : Program K (n + 1)

namespace Program

/-- Polynomial stored in a selected register.  Register zero is always the
newest register. -/
def polynomial {K : Type*} [Field K] :
    {n : ℕ} → Program K n → Fin n → K[X]
  | _, .input, _ => X
  | _, .constant prior a, index =>
      Fin.cases (C a) (fun i => polynomial prior i) index
  | _, .add prior i j, index =>
      Fin.cases (polynomial prior i + polynomial prior j)
        (fun k => polynomial prior k) index
  | _, .sub prior i j, index =>
      Fin.cases (polynomial prior i - polynomial prior j)
        (fun k => polynomial prior k) index
  | _, .mul prior i j, index =>
      Fin.cases (polynomial prior i * polynomial prior j)
        (fun k => polynomial prior k) index
  | _, .squareSubTwo prior i, index =>
      Fin.cases (polynomial prior i * polynomial prior i - C 2)
        (fun k => polynomial prior k) index

/-- Polynomial stored in the newest register. -/
def output {K : Type*} [Field K] : {n : ℕ} → Program K n → K[X]
  | _, .input => X
  | _, .constant _ a => C a
  | _, .add prior i j => polynomial prior i + polynomial prior j
  | _, .sub prior i j => polynomial prior i - polynomial prior j
  | _, .mul prior i j => polynomial prior i * polynomial prior j
  | _, .squareSubTwo prior i =>
      polynomial prior i * polynomial prior i - C 2

/-- Number of multiplication instructions. -/
def mulCount {K : Type*} : {n : ℕ} → Program K n → ℕ
  | _, .input => 0
  | _, .constant prior _ => mulCount prior
  | _, .add prior _ _ => mulCount prior
  | _, .sub prior _ _ => mulCount prior
  | _, .mul prior _ _ => mulCount prior + 1
  | _, .squareSubTwo prior _ => mulCount prior + 1

/-- Every well-typed program contains at least its input register. -/
theorem size_pos {K : Type*} {n : ℕ} (program : Program K n) : 0 < n := by
  cases program <;> omega

/-- Register zero agrees definitionally with `output`. -/
theorem polynomial_zero_eq_output {K : Type*} [Field K]
    {n : ℕ} (program : Program K n) :
    polynomial program ⟨0, size_pos program⟩ = output program := by
  cases program <;> rfl

private theorem two_pow_mono {a b : ℕ} (h : a ≤ b) :
    (2 : ℕ) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

/-- Each multiplication can at most double the largest polynomial degree
already present.  Consequently every register has degree at most `2^m` after
`m` multiplication instructions. -/
theorem polynomial_degree_le {K : Type*} [Field K]
    {n : ℕ} (program : Program K n) (index : Fin n) :
    (polynomial program index).natDegree ≤ 2 ^ mulCount program := by
  induction program with
  | input =>
      have hindex : index = 0 := Fin.eq_zero index
      subst index
      simp [polynomial, mulCount]
  | constant prior a ih =>
      refine Fin.cases ?_ (fun i => ?_) index
      · simp [polynomial, mulCount]
      · simpa [polynomial, mulCount] using ih i
  | add prior i j ih =>
      refine Fin.cases ?_ (fun k => ?_) index
      · change (polynomial prior i + polynomial prior j).natDegree ≤
          2 ^ mulCount prior
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (ih i) (ih j))
      · simpa [polynomial, mulCount] using ih k
  | sub prior i j ih =>
      refine Fin.cases ?_ (fun k => ?_) index
      · change (polynomial prior i - polynomial prior j).natDegree ≤
          2 ^ mulCount prior
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (ih i) (ih j))
      · simpa [polynomial, mulCount] using ih k
  | mul prior i j ih =>
      refine Fin.cases ?_ (fun k => ?_) index
      · change (polynomial prior i * polynomial prior j).natDegree ≤
          2 ^ (mulCount prior + 1)
        calc
          (polynomial prior i * polynomial prior j).natDegree ≤
              (polynomial prior i).natDegree +
                (polynomial prior j).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 2 ^ mulCount prior + 2 ^ mulCount prior :=
            Nat.add_le_add (ih i) (ih j)
          _ = 2 ^ (mulCount prior + 1) := by
            rw [Nat.pow_succ]
            omega
      · change (polynomial prior k).natDegree ≤
          2 ^ (mulCount prior + 1)
        exact (ih k).trans (two_pow_mono (Nat.le_succ _))
  | squareSubTwo prior i ih =>
      refine Fin.cases ?_ (fun k => ?_) index
      · change (polynomial prior i * polynomial prior i - C 2).natDegree ≤
          2 ^ (mulCount prior + 1)
        have hmul :
            (polynomial prior i * polynomial prior i).natDegree ≤
              2 ^ (mulCount prior + 1) := by
          calc
            (polynomial prior i * polynomial prior i).natDegree ≤
                (polynomial prior i).natDegree +
                  (polynomial prior i).natDegree :=
              Polynomial.natDegree_mul_le
            _ ≤ 2 ^ mulCount prior + 2 ^ mulCount prior :=
              Nat.add_le_add (ih i) (ih i)
            _ = 2 ^ (mulCount prior + 1) := by
              rw [Nat.pow_succ]
              omega
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le hmul (by simp))
      · change (polynomial prior k).natDegree ≤
          2 ^ (mulCount prior + 1)
        exact (ih k).trans (two_pow_mono (Nat.le_succ _))

/-- Degree bound for the program output. -/
theorem output_degree_le {K : Type*} [Field K]
    {n : ℕ} (program : Program K n) :
    (output program).natDegree ≤ 2 ^ mulCount program := by
  rw [← polynomial_zero_eq_output program]
  exact polynomial_degree_le program ⟨0, size_pos program⟩

end Program

/-- The shared trace program keeps the latest trace value in register zero and
adds exactly one multiplication instruction per step. -/
def traceProgram (K : Type*) [Field K] :
    (k : ℕ) → Program K (k + 1)
  | 0 => .input
  | k + 1 =>
      .squareSubTwo (traceProgram K k) ⟨0, by omega⟩

/-- The shared program computes the trace polynomial exactly. -/
theorem traceProgram_output {K : Type*} [Field K] (k : ℕ) :
    (traceProgram K k).output = traceIter (X : K[X]) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hzero : (traceProgram K k).polynomial 0 = traceIter (X : K[X]) k :=
        (Program.polynomial_zero_eq_output _).trans ih
      simp [traceProgram, Program.output, hzero, traceIter, pow_two, Polynomial.C_ofNat]

/-- The shared trace program uses exactly one multiplication per trace step. -/
theorem traceProgram_mulCount {K : Type*} [Field K] (k : ℕ) :
    (traceProgram K k).mulCount = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [traceProgram, Program.mulCount, ih]

/-- A shared straight-line converter that is correct on the complete source
seed fibre. -/
structure Converter (p r : ℕ) [Fact (mersenne p).Prime] where
  registerCount : ℕ
  program : Program (ZMod (mersenne p)) registerCount
  positiveDegree : 0 < program.output.natDegree
  mapsFullFibre : ∀ x : ZMod (mersenne p),
    traceIter x (p - 2) = 0 →
    traceIter (program.output.eval x) (r - 2) = 0

/-- Every valid shared straight-line converter uses at least `p-r`
multiplication instructions. -/
theorem converter_mulCount_lower {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (converter : Converter p r) :
    p - r ≤ converter.program.mulCount := by
  have hdegree :
      2 ^ (p - r) ≤ converter.program.output.natDegree :=
    MONSTER_THEOREM h3 hr hrp converter.program.output
      converter.positiveDegree converter.mapsFullFibre
  have hprogram := Program.output_degree_le converter.program
  have hpowers :
      2 ^ (p - r) ≤ 2 ^ converter.program.mulCount :=
    hdegree.trans hprogram
  by_contra! hlt
  exact (not_le_of_gt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)) hpowers

/-- Canonical shared converter: the `(p-r)`-step trace program. -/
def canonicalConverter {p r : ℕ}
    [Fact (mersenne p).Prime]
    (hr : 2 ≤ r) (hrp : r ≤ p) : Converter p r where
  registerCount := p - r + 1
  program := traceProgram (ZMod (mersenne p)) (p - r)
  positiveDegree := by
    rw [traceProgram_output, degree_seedPolynomial]
    positivity
  mapsFullFibre := by
    intro x hx
    rw [traceProgram_output, eval_traceIter, Polynomial.eval_X,
      ← traceIter_add, show p - r + (r - 2) = p - 2 by omega]
    exact hx

/-- The canonical shared converter uses exactly `p-r` multiplications. -/
theorem canonicalConverter_mulCount {p r : ℕ}
    [Fact (mersenne p).Prime]
    (hr : 2 ≤ r) (hrp : r ≤ p) :
    (canonicalConverter hr hrp).program.mulCount = p - r := by
  exact traceProgram_mulCount (K := ZMod (mersenne p)) (p - r)

/-- Exact multiplication-gate optimality for shared straight-line programs. -/
theorem MONSTER_THEOREM_STRAIGHT_LINE_OPTIMALITY {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    (∀ converter : Converter p r,
      p - r ≤ converter.program.mulCount) ∧
    (∃ converter : Converter p r,
      converter.program.mulCount = p - r) := by
  constructor
  · intro converter
    exact converter_mulCount_lower h3 hr hrp converter
  · refine ⟨canonicalConverter hr hrp, ?_⟩
    exact canonicalConverter_mulCount hr hrp

end StraightLine
end MonsterTheorem
