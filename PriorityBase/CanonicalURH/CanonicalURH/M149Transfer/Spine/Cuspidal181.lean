import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace UniversalRHTransfer.Cuspidal181

open scoped BigOperators ComplexConjugate

noncomputable section

/-- Inputs of the normalized cuspidal registry. The attachment must supply
the absolute degree and the reciprocal Euler coefficients (134). -/
structure Data (Row : Type*) where
  degree : Row → ℕ
  degree_pos : ∀ r, 0 < degree r
  h : Row → ℕ → ℂ

variable {Row : Type*}

def X (j : ℕ) : ℕ := 2 ^ j

/-- The ceiling of X / j^d for positive j. The value at j = 0 is immaterial. -/
def Y (d j : ℕ) : ℕ := (X j + j ^ d - 1) / j ^ d

def z (j : ℕ) : ℕ := ⌊(j : ℝ) / (Real.log (j : ℝ)) ^ 2⌋₊

def lcmTo : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmTo n) (n + 1)

def R (j : ℕ) : ℕ := lcmTo (z j)

/-- exp(w) in (138), written in rational arithmetic. -/
def ratio (j : ℕ) : ℚ := 1 + 1 / (R j : ℚ)

/-- Positive part of the reciprocal endpoint difference in (139). -/
def kernel (d j n k : ℕ) : ℚ :=
  max 0 (1 / max (Y d j : ℚ) (max (n : ℚ) (k : ℚ)) -
    1 / min (X j : ℚ) (min (ratio j * (n : ℚ)) (ratio j * (k : ℚ))))

theorem kernel_nonneg (d j n k : ℕ) : 0 ≤ kernel d j n k :=
  le_max_left _ _

theorem kernel_symm (d j n k : ℕ) : kernel d j n k = kernel d j k n := by
  unfold kernel
  rw [max_comm (n : ℚ) (k : ℚ), min_comm (ratio j * (n : ℚ)) (ratio j * (k : ℚ))]

/-- At q = 1 the only remaining lower cutoff is Y < exp(w) n.
The two ranges in block impose n < k < X. -/
def pairValue (d j n k : ℕ) (u : ℕ → ℂ) : ℝ :=
  if (Y d j : ℚ) < ratio j * (n : ℚ) then
    2 * (kernel d j n k : ℝ) * (u n * conj (u k)).re
  else 0

def block (d j : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range (X j), ∑ n ∈ Finset.range k, pairValue d j n k u

def deltaCoeff (D : Data Row) (r : Row) (n : ℕ) : ℂ :=
  D.h r n - (ArithmeticFunction.moebius n : ℂ)

def signedBlock (D : Data Row) (r : Row) (j : ℕ) : ℝ :=
  block (D.degree r) j (deltaCoeff D r)

/-- First clause of (181). The successful levels need not coincide between rows. -/
def Test (D : Data Row) : Prop :=
  ∀ r : Row, ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ signedBlock D r j ≤ 1

theorem block_zero (d j : ℕ) : block d j 0 = 0 := by
  simp [block, pairValue]

theorem signedBlock_of_equal (D : Data Row) (r : Row)
    (heq : ∀ n, D.h r n = (ArithmeticFunction.moebius n : ℂ)) (j : ℕ) :
    signedBlock D r j = 0 := by
  have hd : deltaCoeff D r = 0 := by
    funext n
    simp [deltaCoeff, heq]
  rw [signedBlock, hd, block_zero]

theorem pair_parallelogram (d j n k : ℕ) (u v : ℕ → ℂ) :
    pairValue d j n k (u + v) + pairValue d j n k (u - v) =
      2 * (pairValue d j n k u + pairValue d j n k v) := by
  by_cases h : (Y d j : ℚ) < ratio j * (n : ℚ)
  · simp only [pairValue, if_pos h, Pi.add_apply, Pi.sub_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  · simp [pairValue,h]

/-- Exact cancellation of the two mixed contributions for opposite signs.
No positivity of the off-diagonal form is assumed. -/
theorem block_parallelogram (d j : ℕ) (u v : ℕ → ℂ) :
    block d j (u + v) + block d j (u - v) =
      2 * (block d j u + block d j v) := by
  unfold block
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun n _ => pair_parallelogram d j n k u v

/-- Explicit analytic input from the two alternatives of (172).
Neither the source hypotheses nor the dichotomy are asserted here. -/
structure Dichotomy (D : Data Row) (line : Row → Prop) : Prop where
  small : ∀ r, line r → ∃ N : ℕ, ∀ j ≥ N, signedBlock D r j ≤ 1
  large : ∀ r, ¬ line r → ∃ N : ℕ, ∀ j ≥ N, 1 < signedBlock D r j

theorem test_iff_of_dichotomy {D : Data Row} {line : Row → Prop}
    (laws : Dichotomy D line) : Test D ↔ ∀ r, line r := by
  constructor
  · intro test r
    by_contra h
    obtain ⟨N, hN⟩ := laws.large r h
    obtain ⟨j, hj, hj'⟩ := test r N
    exact (not_le_of_gt (hN j hj)) hj'
  · intro allRows r J
    obtain ⟨N, hN⟩ := laws.small r (allRows r)
    exact ⟨max J N, le_max_left _ _, hN _ (le_max_right _ _)⟩

end
end UniversalRHTransfer.Cuspidal181
