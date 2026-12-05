import AttackOnTPC.ArithmeticCore
import AttackOnTPC.PrimeQuarterGap

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnTPC.TraceReceiver

/-! Small independent logical receiver on the literal existing arithmetic
endpoint types. The upstream AHVRPNT/HVR readout is supplied as a real
sequence, with an explicit exact-normalization hypothesis. This file
does not claim to derive that sequence from the critical-line measure. -/

def ExactRatioReadout (A : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → A n = QuarterGap.ratio n

def primeGate (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then max 0 (2 * A n - 1) else 0

def pairWeight (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  primeGate A n * primeGate A (n + 2)

def finiteTrace (A : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range X, pairWeight A n

/-- The arithmetic frontier, expressed solely in spectral coordinates. -/
def TraceUnbounded (A : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ X : ℕ, B < finiteTrace A X

theorem gate_eq_primeIndicator (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (n : ℕ) : primeGate A n = if n.Prime then 1 else 0 := by
  classical
  by_cases hn : 2 ≤ n
  · rw [primeGate, if_pos hn, hA n hn]
    by_cases hp : n.Prime
    · rw [if_pos hp, QuarterGap.ratio_eq_one_of_prime hp]
      norm_num
    · rw [if_neg hp]
      have hle : QuarterGap.ratio n ≤ (1 / 2 : ℝ) :=
        le_of_not_gt (fun h => hp ((QuarterGap.prime_iff_half_lt_ratio hn).mpr h))
      exact max_eq_left (by linarith)
  · have hp : ¬ n.Prime := fun hp => hn hp.two_le
    simp [primeGate, hn, hp]

theorem pairWeight_eq_gram (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (n : ℕ) : pairWeight A n = gramDiagonal n := by
  classical
  unfold pairWeight
  rw [gate_eq_primeIndicator A hA n, gate_eq_primeIndicator A hA (n + 2)]
  by_cases hp : n.Prime <;> by_cases hq : (n + 2).Prime <;>
    simp [gramDiagonal, TwinAt, hp, hq]

theorem pairWeight_bounds (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (n : ℕ) : 0 ≤ pairWeight A n ∧ pairWeight A n ≤ 1 := by
  classical
  rw [pairWeight_eq_gram A hA n]
  by_cases ht : TwinAt n <;> simp [gramDiagonal, ht]

theorem finiteTrace_eq_gramTrace (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (X : ℕ) : finiteTrace A X = ∑ n ∈ Finset.range X, gramDiagonal n := by
  unfold finiteTrace
  exact Finset.sum_congr rfl (fun n _ => pairWeight_eq_gram A hA n)

theorem finiteTrace_le_cutoff (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (X : ℕ) : finiteTrace A X ≤ (X : ℝ) := by
  unfold finiteTrace
  calc
    _ ≤ ∑ _n ∈ Finset.range X, (1 : ℝ) :=
      Finset.sum_le_sum (fun n _ => (pairWeight_bounds A hA n).2)
    _ = _ := by simp

theorem finiteTrace_mono (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    {X Y : ℕ} (hXY : X ≤ Y) : finiteTrace A X ≤ finiteTrace A Y := by
  unfold finiteTrace
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hXY)
    (fun n _ _ => (pairWeight_bounds A hA n).1)

/-- If no pair occurs beyond R, the actual diagonal trace is bounded
by R independently of the cutoff. -/
theorem finiteTrace_bounded_of_empty_tail (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (R : ℕ)
    (hEmpty : ∀ n : ℕ, R ≤ n → ¬ TwinAt n) :
    ∀ X : ℕ, finiteTrace A X ≤ (R : ℝ) := by
  classical
  intro X
  by_cases hXR : X ≤ R
  · exact (finiteTrace_le_cutoff A hA X).trans (by exact_mod_cast hXR)
  · have hRX : R ≤ X := by omega
    have he : finiteTrace A R = finiteTrace A X := by
      unfold finiteTrace
      apply Finset.sum_subset (Finset.range_mono hRX)
      intro n _ hn
      have hRn : R ≤ n := by
        by_contra h
        exact hn (Finset.mem_range.mpr (by omega))
      rw [pairWeight_eq_gram A hA n]
      simp [gramDiagonal, hEmpty n hRn]
    rw [← he]
    exact finiteTrace_le_cutoff A hA R

theorem TPC_OF_UNBOUNDED_TRACE (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hTrace : TraceUnbounded A) :
    TwinPrimeConjecture := by
  classical
  intro R
  by_contra hnone
  have hEmpty : ∀ n : ℕ, R ≤ n → ¬ TwinAt n :=
    fun n hn ht => hnone ⟨n, hn, ht⟩
  obtain ⟨X, hX⟩ := hTrace (R : ℝ)
  exact (not_lt_of_ge (finiteTrace_bounded_of_empty_tail A hA R hEmpty X)) hX

theorem UNBOUNDED_TRACE_OF_TPC (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hTPC : TwinPrimeConjecture) :
    TraceUnbounded A := by
  classical
  have hc : ∀ k : ℕ, ∃ X : ℕ, (k : ℝ) ≤ finiteTrace A X := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [finiteTrace]⟩
    | succ k ih =>
      obtain ⟨X, hX⟩ := ih
      obtain ⟨n, hn, ht⟩ := hTPC X
      have hmon := finiteTrace_mono A hA hn
      have hone : pairWeight A n = 1 := by
        rw [pairWeight_eq_gram A hA n]
        simp [gramDiagonal, ht]
      refine ⟨n + 1, ?_⟩
      change ((k + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), pairWeight A j
      rw [Finset.sum_range_succ, hone, Nat.cast_add, Nat.cast_one]
      change (k : ℝ) + 1 ≤ finiteTrace A n + 1
      linarith
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt B
  obtain ⟨X, hX⟩ := hc k
  exact ⟨X, hk.trans_le hX⟩

theorem TPC_IFF_UNBOUNDED_TRACE (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    TwinPrimeConjecture ↔ TraceUnbounded A :=
  ⟨UNBOUNDED_TRACE_OF_TPC A hA, TPC_OF_UNBOUNDED_TRACE A hA⟩

/-- The selected conditional receiving endpoint. It consumes only two
mathematical assumptions about the supplied spectral sequence. -/
theorem TRACE_GP_GGH_TPC_CONDITIONAL (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hTrace : TraceUnbounded A) :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  have ht := TPC_OF_UNBOUNDED_TRACE A hA hTrace
  exact ⟨TPC_IFF_GP_TAIL_FLOOR.mp ht, TPC_IFF_GGH_TAIL_SATURATION.mp ht, ht⟩

end AttackOnTPC.TraceReceiver
