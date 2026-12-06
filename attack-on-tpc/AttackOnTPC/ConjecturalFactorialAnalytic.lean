import AttackOnTPC.ArithmeticCore

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnTPC.ConjecturalClosure

/-!
The exact twin-prime factorial series from the TPC status note.

The definitions below select the actual base-two factorial series and its
ordinary rational truncations.  The two difficult analytical statements are
kept as fields of `TwinPrimeFactorialAnalyticModel`: strict tail positivity
detects a later twin, and positivity of every tail is equivalent to the
Liouville approximation property.  The generic receiving theorems add no TPC
axiom.
-/

/-- A twin-prime start strictly beyond the threshold. -/
def StrictTwinTail (N : ℕ) : Prop :=
  ∃ n : ℕ, N < n ∧ TwinAt n

theorem TPC_IFF_STRICT_TWIN_TAIL :
    TwinPrimeConjecture ↔ ∀ N : ℕ, StrictTwinTail N := by
  constructor
  · intro h N
    obtain ⟨n, hn, ht⟩ := h (N + 1)
    exact ⟨n, by omega, ht⟩
  · intro h R
    obtain ⟨n, hn, ht⟩ := h R
    exact ⟨n, hn.le, ht⟩

def twinPrimeFactorialTerm (n : ℕ) : ℝ := by
  classical
  exact if TwinAt n then 1 / (2 : ℝ) ^ n.factorial else 0

def twinPrimeFactorialValue : ℝ :=
  ∑' n : ℕ, twinPrimeFactorialTerm n

def twinPrimeFactorialRatTerm (n : ℕ) : ℚ := by
  classical
  exact if TwinAt n then 1 / (2 : ℚ) ^ n.factorial else 0

def twinPrimeFactorialTruncation (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (N + 1), twinPrimeFactorialRatTerm n

def twinPrimeFactorialTail (N : ℕ) : ℝ :=
  twinPrimeFactorialValue - (twinPrimeFactorialTruncation N : ℝ)

/-- The approximation formulation used for the selected twin-prime constant.
The positive lower bound excludes eventually exact rational truncations. -/
def LiouvilleApproximation (x : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ p : ℤ, ∃ q : ℕ,
    1 < q ∧
      0 < |x - (p : ℝ) / (q : ℝ)| ∧
      |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ m

/-- Exact analytical interface for the selected series.  It contains no
inhabitant of TPC or of the Liouville property. -/
structure TwinPrimeFactorialAnalyticModel : Prop where
  summable : Summable twinPrimeFactorialTerm
  tail_positive_iff :
    ∀ N : ℕ, 0 < twinPrimeFactorialTail N ↔ StrictTwinTail N
  liouville_iff_tail_positive :
    LiouvilleApproximation twinPrimeFactorialValue ↔
      ∀ N : ℕ, 0 < twinPrimeFactorialTail N

def FactorialTailPositive : Prop :=
  ∀ N : ℕ, 0 < twinPrimeFactorialTail N

theorem FACTORIAL_RESIDUAL_POSITIVE_IFF_STRICT_TWIN_TAIL
    (M : TwinPrimeFactorialAnalyticModel) (N : ℕ) :
    0 < twinPrimeFactorialValue -
        (twinPrimeFactorialTruncation N : ℝ) ↔
      StrictTwinTail N := by
  change 0 < twinPrimeFactorialTail N ↔ StrictTwinTail N
  exact M.tail_positive_iff N

theorem TPC_IFF_FACTORIAL_TAIL_POSITIVE
    (M : TwinPrimeFactorialAnalyticModel) :
    TwinPrimeConjecture ↔ FactorialTailPositive := by
  rw [TPC_IFF_STRICT_TWIN_TAIL]
  unfold FactorialTailPositive
  constructor
  · intro h N
    exact (M.tail_positive_iff N).2 (h N)
  · intro h N
    exact (M.tail_positive_iff N).1 (h N)

theorem TPC_IFF_FACTORIAL_MODEL_LIOUVILLE
    (M : TwinPrimeFactorialAnalyticModel) :
    TwinPrimeConjecture ↔
      LiouvilleApproximation twinPrimeFactorialValue :=
  (TPC_IFF_FACTORIAL_TAIL_POSITIVE M).trans
    M.liouville_iff_tail_positive.symm

theorem FACTORIAL_TAIL_POSITIVE_IFF_LIOUVILLE
    (M : TwinPrimeFactorialAnalyticModel) :
    FactorialTailPositive ↔
      LiouvilleApproximation twinPrimeFactorialValue :=
  M.liouville_iff_tail_positive.symm

end AttackOnTPC.ConjecturalClosure
