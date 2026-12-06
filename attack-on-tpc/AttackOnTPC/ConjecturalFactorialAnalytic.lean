import AttackOnTPC.ArithmeticCore
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnTPC.ConjecturalClosure

/-!
The exact twin-prime factorial series from the TPC status note.

The definitions below select the actual base-two factorial series and its
ordinary rational truncations. Summability is theoremic: the selected terms
are pointwise dominated by the standard base-two Liouville series. Residual
positivity is also proved theoremically. The sole remaining analytical
statement is kept as a field of `TwinPrimeFactorialAnalyticModel`: positivity
of every tail is equivalent to Mathlib's standard Liouville predicate. The
generic receiving theorems add no TPC axiom.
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

theorem twinPrimeFactorialTerm_nonneg (n : ℕ) :
    0 ≤ twinPrimeFactorialTerm n := by
  classical
  unfold twinPrimeFactorialTerm
  split_ifs
  · positivity
  · exact le_rfl

theorem twinPrimeFactorialTerm_le_liouvilleTerm (n : ℕ) :
    twinPrimeFactorialTerm n ≤ 1 / (2 : ℝ) ^ n.factorial := by
  classical
  unfold twinPrimeFactorialTerm
  split_ifs
  · exact le_rfl
  · positivity

/-- The selected subseries converges without a conjectural input. -/
theorem TWIN_PRIME_FACTORIAL_TERM_SUMMABLE :
    Summable twinPrimeFactorialTerm :=
  (LiouvilleNumber.summable (m := (2 : ℝ)) (by norm_num)).of_nonneg_of_le
    twinPrimeFactorialTerm_nonneg twinPrimeFactorialTerm_le_liouvilleTerm

/-- The real cast of the rational coefficient is the selected real coefficient. -/
@[simp] theorem twinPrimeFactorialRatTerm_cast (n : ℕ) :
    ((twinPrimeFactorialRatTerm n : ℚ) : ℝ) =
      twinPrimeFactorialTerm n := by
  classical
  by_cases h : TwinAt n
  · simp [twinPrimeFactorialRatTerm, twinPrimeFactorialTerm, h]
  · simp [twinPrimeFactorialRatTerm, twinPrimeFactorialTerm, h]

@[simp] theorem twinPrimeFactorialTruncation_cast (N : ℕ) :
    ((twinPrimeFactorialTruncation N : ℚ) : ℝ) =
      ∑ n ∈ Finset.range (N + 1), twinPrimeFactorialTerm n := by
  simp [twinPrimeFactorialTruncation]

/-- The residual is exactly the shifted nonnegative subseries. -/
theorem twinPrimeFactorialTail_eq_tsum_nat_add (N : ℕ) :
    twinPrimeFactorialTail N =
      ∑' i : ℕ, twinPrimeFactorialTerm (i + (N + 1)) := by
  unfold twinPrimeFactorialTail twinPrimeFactorialValue
  rw [twinPrimeFactorialTruncation_cast]
  rw [← TWIN_PRIME_FACTORIAL_TERM_SUMMABLE.sum_add_tsum_nat_add (N + 1)]
  ring

/-- Tail positivity is an exact theoremic finite/infinite junction. -/
theorem FACTORIAL_TAIL_POSITIVE_IFF_STRICT_TWIN_TAIL (N : ℕ) :
    0 < twinPrimeFactorialTail N ↔ StrictTwinTail N := by
  rw [twinPrimeFactorialTail_eq_tsum_nat_add]
  constructor
  · intro hpos
    by_contra htail
    unfold StrictTwinTail at htail
    push Not at htail
    have hzero :
        (fun i : ℕ => twinPrimeFactorialTerm (i + (N + 1))) =
          fun _ => 0 := by
      funext i
      have hnot : ¬ TwinAt (i + (N + 1)) :=
        htail (i + (N + 1)) (by omega)
      simp [twinPrimeFactorialTerm, hnot]
    have hsumzero :
        (∑' i : ℕ, twinPrimeFactorialTerm (i + (N + 1))) = 0 := by
      rw [hzero]
      simp
    rw [hsumzero] at hpos
    exact (lt_irrefl 0) hpos
  · rintro ⟨n, hn, ht⟩
    have hsum :
        Summable (fun i : ℕ =>
          twinPrimeFactorialTerm (i + (N + 1))) :=
      (summable_nat_add_iff (N + 1)).2
        TWIN_PRIME_FACTORIAL_TERM_SUMMABLE
    have hindex : n - (N + 1) + (N + 1) = n := by omega
    refine hsum.tsum_pos (fun i => twinPrimeFactorialTerm_nonneg _) (n - (N + 1)) ?_
    rw [hindex]
    simp [twinPrimeFactorialTerm, ht]

/-- Use Mathlib's standard Liouville predicate for the selected constant.
It is the direct input to Mathlib's formal Liouville transcendence theorem. -/
abbrev LiouvilleApproximation (x : ℝ) : Prop := Liouville x

/-- Exact remaining analytical interface for the selected series. It contains
no inhabitant of TPC or of the Liouville property. Summability and residual
positivity are no longer axiom fields. -/
structure TwinPrimeFactorialAnalyticModel : Prop where
  liouville_iff_tail_positive :
    LiouvilleApproximation twinPrimeFactorialValue ↔
      ∀ N : ℕ, 0 < twinPrimeFactorialTail N

def FactorialTailPositive : Prop :=
  ∀ N : ℕ, 0 < twinPrimeFactorialTail N

theorem FACTORIAL_RESIDUAL_POSITIVE_IFF_STRICT_TWIN_TAIL (N : ℕ) :
    0 < twinPrimeFactorialValue -
        (twinPrimeFactorialTruncation N : ℝ) ↔
      StrictTwinTail N := by
  change 0 < twinPrimeFactorialTail N ↔ StrictTwinTail N
  exact FACTORIAL_TAIL_POSITIVE_IFF_STRICT_TWIN_TAIL N

theorem TPC_IFF_FACTORIAL_TAIL_POSITIVE :
    TwinPrimeConjecture ↔ FactorialTailPositive := by
  rw [TPC_IFF_STRICT_TWIN_TAIL]
  unfold FactorialTailPositive
  constructor
  · intro h N
    exact (FACTORIAL_TAIL_POSITIVE_IFF_STRICT_TWIN_TAIL N).2 (h N)
  · intro h N
    exact (FACTORIAL_TAIL_POSITIVE_IFF_STRICT_TWIN_TAIL N).1 (h N)

theorem TPC_IFF_FACTORIAL_MODEL_LIOUVILLE
    (M : TwinPrimeFactorialAnalyticModel) :
    TwinPrimeConjecture ↔
      LiouvilleApproximation twinPrimeFactorialValue :=
  TPC_IFF_FACTORIAL_TAIL_POSITIVE.trans
    M.liouville_iff_tail_positive.symm

theorem FACTORIAL_TAIL_POSITIVE_IFF_LIOUVILLE
    (M : TwinPrimeFactorialAnalyticModel) :
    FactorialTailPositive ↔
      LiouvilleApproximation twinPrimeFactorialValue :=
  M.liouville_iff_tail_positive.symm

theorem TPC_TO_FACTORIAL_IRRATIONAL
    (M : TwinPrimeFactorialAnalyticModel)
    (hTPC : TwinPrimeConjecture) :
    Irrational twinPrimeFactorialValue :=
  Liouville.irrational ((TPC_IFF_FACTORIAL_MODEL_LIOUVILLE M).mp hTPC)

theorem TPC_TO_FACTORIAL_TRANSCENDENTAL
    (M : TwinPrimeFactorialAnalyticModel)
    (hTPC : TwinPrimeConjecture) :
    Transcendental ℤ twinPrimeFactorialValue :=
  Liouville.transcendental ((TPC_IFF_FACTORIAL_MODEL_LIOUVILLE M).mp hTPC)

#print axioms TWIN_PRIME_FACTORIAL_TERM_SUMMABLE
#print axioms FACTORIAL_TAIL_POSITIVE_IFF_STRICT_TWIN_TAIL
#print axioms TPC_IFF_FACTORIAL_TAIL_POSITIVE
#print axioms TPC_TO_FACTORIAL_TRANSCENDENTAL

end AttackOnTPC.ConjecturalClosure
