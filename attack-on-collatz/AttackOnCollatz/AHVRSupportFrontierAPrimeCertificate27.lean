import Mathlib.Data.Nat.Prime.Defs
import AttackOnCollatz.AHVRSupportFrontierAPrimeCore27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Minimal executable prime-coalescence batches

The definitions here are independent of the legacy AHVR aggregate modules. A
raw certificate contains only a smaller-prime candidate and two shortcut
iterate counts. Its Boolean checker verifies the exact coalescence statement.
The focused prime-definition import supplies the executable `Nat.Prime`
decision instance without broadening to the legacy analytic import tree.
-/

structure FrontierARawPrimeCoalescenceCert27 where
  q : ℕ
  leftSteps : ℕ
  rightSteps : ℕ
  deriving Repr, DecidableEq

def FrontierAValidPrimeCoalescenceCert27
    (p : ℕ) (cert : FrontierARawPrimeCoalescenceCert27) : Prop :=
  Nat.Prime cert.q ∧ cert.q < p ∧
    iterate cert.leftSteps p = iterate cert.rightSteps cert.q

/-- Componentwise executable checker. Keeping the three decisions explicit
avoids asking typeclass synthesis to unfold the named validity predicate. -/
def FrontierACheckPrimeCoalescenceCert27
    (p : ℕ) (cert : FrontierARawPrimeCoalescenceCert27) : Bool :=
  decide (Nat.Prime cert.q) &&
    (decide (cert.q < p) &&
      decide (iterate cert.leftSteps p = iterate cert.rightSteps cert.q))

theorem frontierACheckPrimeCoalescenceCert27_eq_true_iff
    (p : ℕ) (cert : FrontierARawPrimeCoalescenceCert27) :
    FrontierACheckPrimeCoalescenceCert27 p cert = true ↔
      FrontierAValidPrimeCoalescenceCert27 p cert := by
  simp [FrontierACheckPrimeCoalescenceCert27,
    FrontierAValidPrimeCoalescenceCert27, Bool.and_eq_true]

/-- Prime inputs requiring certificates at the finite cutoff `X`. -/
def frontierAPrimeCoalescenceInputs27 (X : ℕ) : Finset ℕ :=
  ((Finset.Icc 0 X).filter Nat.Prime).filter (fun p => 2 < p)

structure FrontierARawPrimeCoalescenceBatch27 (X : ℕ) where
  certificate :
    ↥(frontierAPrimeCoalescenceInputs27 X) →
      FrontierARawPrimeCoalescenceCert27

namespace FrontierARawPrimeCoalescenceBatch27

def Valid {X : ℕ} (batch : FrontierARawPrimeCoalescenceBatch27 X) : Prop :=
  ∀ i : ↥(frontierAPrimeCoalescenceInputs27 X),
    FrontierAValidPrimeCoalescenceCert27 i.1 (batch.certificate i)

def check {X : ℕ} (batch : FrontierARawPrimeCoalescenceBatch27 X) : Bool :=
  (frontierAPrimeCoalescenceInputs27 X).attach.toList.all
    (fun i => FrontierACheckPrimeCoalescenceCert27 i.1 (batch.certificate i))

theorem check_eq_true_iff {X : ℕ}
    (batch : FrontierARawPrimeCoalescenceBatch27 X) :
    batch.check = true ↔ batch.Valid := by
  simp [check, Valid, List.all_eq_true,
    frontierACheckPrimeCoalescenceCert27_eq_true_iff]

end FrontierARawPrimeCoalescenceBatch27

/-- One proposition-level descent witness can be encoded as one accepted raw
certificate. -/
theorem exists_checkedFrontierARawPrimeCoalescenceCert27
    (hDescent : FrontierAPrimeCoalescenceDescent27)
    (p : ℕ) (hp : Nat.Prime p) (hpgt : 2 < p) :
    ∃ cert : FrontierARawPrimeCoalescenceCert27,
      FrontierACheckPrimeCoalescenceCert27 p cert = true := by
  obtain ⟨q, hqPrime, hqLt, r, s, hMeet⟩ := hDescent p hp hpgt
  refine ⟨{ q := q, leftSteps := r, rightSteps := s }, ?_⟩
  apply (frontierACheckPrimeCoalescenceCert27_eq_true_iff p _).2
  exact ⟨hqPrime, hqLt, hMeet⟩

/-- Every finite prime cutoff admits one Boolean-accepted raw batch. This is a
formal closure theorem; it does not provide a separately evaluated concrete
batch artifact. -/
theorem exists_checkedFrontierARawPrimeCoalescenceBatch27
    (hDescent : FrontierAPrimeCoalescenceDescent27) (X : ℕ) :
    ∃ batch : FrontierARawPrimeCoalescenceBatch27 X,
      batch.check = true := by
  classical
  have hex :
      ∀ i : ↥(frontierAPrimeCoalescenceInputs27 X),
        ∃ cert : FrontierARawPrimeCoalescenceCert27,
          FrontierACheckPrimeCoalescenceCert27 i.1 cert = true := by
    intro i
    rcases Finset.mem_filter.mp i.2 with ⟨hiPrimeSet, hiGt⟩
    have hiPrime : Nat.Prime i.1 :=
      (Finset.mem_filter.mp hiPrimeSet).2
    exact exists_checkedFrontierARawPrimeCoalescenceCert27
      hDescent i.1 hiPrime hiGt
  let certFn :
      ∀ i : ↥(frontierAPrimeCoalescenceInputs27 X),
        FrontierARawPrimeCoalescenceCert27 :=
    fun i => Classical.choose (hex i)
  let batch : FrontierARawPrimeCoalescenceBatch27 X :=
    { certificate := certFn }
  refine ⟨batch, ?_⟩
  apply (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff batch).2
  intro i
  have hChecked := Classical.choose_spec (hex i)
  have hValid :=
    (frontierACheckPrimeCoalescenceCert27_eq_true_iff i.1 (certFn i)).1
      (by simpa [certFn] using hChecked)
  simpa [batch] using hValid

/-- A Boolean-accepted finite batch exists at every cutoff. -/
def FrontierACheckedPrimeCoalescenceBatchFamily27 : Prop :=
  ∀ X : ℕ, ∃ batch : FrontierARawPrimeCoalescenceBatch27 X,
    batch.check = true

theorem checkedFrontierAPrimeCoalescenceBatchFamily27_of_descent
    (hDescent : FrontierAPrimeCoalescenceDescent27) :
    FrontierACheckedPrimeCoalescenceBatchFamily27 := by
  intro X
  exact exists_checkedFrontierARawPrimeCoalescenceBatch27 hDescent X

/-- Public finite-batch formal closure from the structurally merged FRONTIER_A
witness and the explicit predecessor-density premise. -/
theorem FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_CHECKED_PRIME_BATCH_FAMILY
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    FrontierACheckedPrimeCoalescenceBatchFamily27 :=
  checkedFrontierAPrimeCoalescenceBatchFamily27_of_descent
    (FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_PRIME_COALESCENCE_CORE
      W hPred)

end AttackOnCollatz
