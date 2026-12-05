import AttackOnCollatz.FiniteReindex

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- A finite nonnegative kernel of column mass at most one contracts L1.
This is the arithmetic smoothing mechanism; no prime estimate is used. -/
theorem kernel_l1_contraction {α β : Type}
    (s : Finset α) (t : Finset β) (K : α → β → ℝ)
    (a b : α → ℝ)
    (hnonneg : ∀ m ∈ s, ∀ n ∈ t, 0 ≤ K m n)
    (hcolumn : ∀ m ∈ s, (∑ n ∈ t, K m n) ≤ 1) :
    (∑ n ∈ t, |(∑ m ∈ s, a m * K m n) -
      (∑ m ∈ s, b m * K m n)|) ≤ ∑ m ∈ s, |a m - b m| := by
  classical
  calc
    _ ≤ ∑ n ∈ t, ∑ m ∈ s, |a m - b m| * K m n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ m ∈ s, (a m * K m n - b m * K m n)| ≤
            ∑ m ∈ s, |a m * K m n - b m * K m n| := by
          simpa only [Real.norm_eq_abs] using
            (norm_sum_le s (fun m => a m * K m n - b m * K m n))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [← sub_mul, abs_mul, abs_of_nonneg (hnonneg m hm n hn)]
    _ = ∑ m ∈ s, |a m - b m| * (∑ n ∈ t, K m n) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
    _ ≤ ∑ m ∈ s, |a m - b m| := by
      apply Finset.sum_le_sum
      intro m hm
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (hcolumn m hm) (abs_nonneg (a m - b m)))

/-- Literal uniform forward shift kernel, defined by a finite interval. -/
def arithmeticShiftKernel (H m n : ℕ) : ℝ :=
  if m < n ∧ n ≤ m + H then (H : ℝ)⁻¹ else 0

def primeInputWeight (X m : ℕ) : ℝ :=
  if Nat.Prime m then ((primesUpTo X).card : ℝ)⁻¹ else 0

def mangoldtInputWeight (X m : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt m : ℝ) / (X : ℝ)

/-- The input discrepancy is an actual arithmetic sum, not a basin observable. -/
def primeMangoldtDefect (X : ℕ) : ℝ :=
  ∑ m ∈ starts X, |primeInputWeight X m - mangoldtInputWeight X m|

def arithmeticPush (X H : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ starts X, a m * arithmeticShiftKernel H m n

def mangoldtWindow (X H n : ℕ) : ℝ :=
  arithmeticPush X H (mangoldtInputWeight X) n

def mangoldtWindowDefect (X H : ℕ) : ℝ :=
  ∑ n ∈ starts (X+H), |mangoldtWindow X H n - uniformMass X n|

/-- All H admissible shifted values occur inside starts (X+H).
The exact column normalization is an elementary finite identity. -/
theorem arithmeticShiftKernel_column (X H m : ℕ)
    (hH : 0 < H) (hm : m ∈ starts X) :
    (∑ n ∈ starts (X+H), arithmeticShiftKernel H m n) = 1 := by
  classical
  have hmem := Finset.mem_Icc.mp hm
  let W := Finset.Icc (m+1) (m+H)
  have hsub : W ⊆ starts (X+H) := by
    intro n hn
    have h := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hz : (∑ n ∈ W, arithmeticShiftKernel H m n) =
      ∑ n ∈ starts (X+H), arithmeticShiftKernel H m n := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    have hh : ¬ (m < n ∧ n ≤ m+H) := by
      intro h
      apply hnot
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    simp [arithmeticShiftKernel, hh]
  rw [← hz]
  have hsum : (∑ n ∈ W, arithmeticShiftKernel H m n) =
      ∑ _n ∈ W, (H : ℝ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro n hn
    have h := Finset.mem_Icc.mp hn
    simp [arithmeticShiftKernel, show m < n by omega, h.2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hc : W.card = H := by
    dsimp [W]
    rw [Nat.card_Icc]
    omega
  rw [hc]
  have hreal : (H : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hH)
  field_simp [hreal]

theorem arithmeticPush_l1_le (X H : ℕ) (hH : 0 < H) (a b : ℕ → ℝ) :
    (∑ n ∈ starts (X+H), |arithmeticPush X H a n - arithmeticPush X H b n|) ≤
      ∑ m ∈ starts X, |a m - b m| := by
  unfold arithmeticPush
  apply kernel_l1_contraction
  · intro m hm n hn
    unfold arithmeticShiftKernel
    split <;> positivity
  · intro m hm
    exact (arithmeticShiftKernel_column X H m hH hm).le

/-- Finite reindexing between the pair-sampling law and the arithmetic
kernel. Its proof is still to be supplied: no global axiom is declared. -/
def PrimeWindowKernelIdentity : Prop :=
  ∀ X H : ℕ, 2 ≤ X → 0 < H → ∀ n : ℕ,
    windowMass X H n = arithmeticPush X H (primeInputWeight X) n

/-- Once exact finite reindexing is supplied, separate pure input-weight
normalization from the von Mangoldt short-interval discrepancy. -/
theorem windowDefect_le_arithmetic_defects
    (hkernel : PrimeWindowKernelIdentity) (X H : ℕ)
    (hX : 2 ≤ X) (hH : 0 < H) :
    windowDefect X H ≤ primeMangoldtDefect X + mangoldtWindowDefect X H := by
  classical
  unfold windowDefect mangoldtWindowDefect
  calc
    _ ≤ ∑ n ∈ starts (X+H),
      (|windowMass X H n - mangoldtWindow X H n| +
        |mangoldtWindow X H n - uniformMass X n|) := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        |windowMass X H n - uniformMass X n| =
          |(windowMass X H n - mangoldtWindow X H n) +
            (mangoldtWindow X H n - uniformMass X n)| := by
              congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ _ := by
      apply add_le_add_right
      simp only [hkernel X H hX hH, mangoldtWindow, primeMangoldtDefect]
      exact arithmeticPush_l1_le X H hH _ _

/-- An arithmetic-only finite variance; it matches the literal
ShortIntervalMeanSquare input on forward integer windows. -/
def mangoldtWindowVariance (X H : ℕ) : ℝ :=
  ∑ a ∈ starts X, (chebyshevPsi (a+H) - chebyshevPsi a - (H : ℝ))^2

/-- Exact target for the boundary and Cauchy–Schwarz calculation.
It is an open finite lemma, not an admitted bound or asymptotic conclusion. -/
def MangoldtWindowVarianceBound : Prop :=
  ∀ X H : ℕ, 2 ≤ X → 0 < H → H < X →
    mangoldtWindowDefect X H ≤
      Real.sqrt (mangoldtWindowVariance X H / ((X : ℝ) * (H : ℝ)^2)) +
      (2 * (H : ℝ) + 1) * (1 + Real.log (X : ℝ)) / (X : ℝ)

/-- Arithmetic budget at a single cutoff, independent of all Collatz data. -/
theorem windowDefect_le_variance_budget
    (hkernel : PrimeWindowKernelIdentity) (hvar : MangoldtWindowVarianceBound)
    (X H : ℕ) (hX : 2 ≤ X) (hH : 0 < H) (hHX : H < X) :
    windowDefect X H ≤
      primeMangoldtDefect X +
      (Real.sqrt (mangoldtWindowVariance X H / ((X : ℝ) * (H : ℝ)^2)) +
        (2 * (H : ℝ) + 1) * (1 + Real.log (X : ℝ)) / (X : ℝ)) :=
  (windowDefect_le_arithmetic_defects hkernel X H hX hH).trans
    (add_le_add_left (hvar X H hX hH hHX) _)

end AttackOnCollatz
