import AttackOnCollatz.AHVRSupportFrontierAPrimeGenerator27
import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificateTransfer27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Chunked generated prime checker

Large monolithic finite cutoffs can exceed kernel reduction limits even though
each individual certificate is small. This module isolates closed prime
intervals, checks each interval independently, and exposes proposition-level
validity for later assembly. No native evaluator is used.
-/

/-- Prime inputs strictly above two in one closed interval. -/
def frontierAPrimeCoalescenceIntervalInputs27 (L U : ℕ) : Finset ℕ :=
  ((Finset.Icc L U).filter Nat.Prime).filter (fun p => 2 < p)

/-- The fixed-`2` certificate generated for one input and one fuel. -/
def frontierAGeneratedPrimeIntervalCert27
    (fuel p : ℕ) : FrontierARawPrimeCoalescenceCert27 where
  q := 2
  leftSteps := frontierAStepsToTwoFuel27 fuel p
  rightSteps := 0

/-- A single accepted generated certificate proves that its source reaches
`1`. This is the proof-producing fallback when an aggregate list checker is too
large for kernel normalization. -/
theorem frontierAPrime_reaches_one_of_generatedCertCheck
    {fuel p : ℕ}
    (hcheck : FrontierACheckPrimeCoalescenceCert27 p
      (frontierAGeneratedPrimeIntervalCert27 fuel p) = true) :
    ReachesOne p := by
  have hvalid : FrontierAValidPrimeCoalescenceCert27 p
      (frontierAGeneratedPrimeIntervalCert27 fuel p) :=
    (frontierACheckPrimeCoalescenceCert27_eq_true_iff p
      (frontierAGeneratedPrimeIntervalCert27 fuel p)).1 hcheck
  exact reachesOne_of_validPrimeCoalescenceCert27_to_two hvalid rfl rfl

/-- Independent Boolean checker for one closed prime interval. -/
def frontierAGeneratedPrimeIntervalCheck27
    (L U fuel : ℕ) : Bool :=
  (frontierAPrimeCoalescenceIntervalInputs27 L U).attach.toList.all
    (fun i => FrontierACheckPrimeCoalescenceCert27 i.1
      (frontierAGeneratedPrimeIntervalCert27 fuel i.1))

/-- Proposition-level validity of one generated prime interval. -/
def FrontierAGeneratedPrimeIntervalValid27
    (L U fuel : ℕ) : Prop :=
  ∀ p : ℕ, p ∈ frontierAPrimeCoalescenceIntervalInputs27 L U →
    FrontierAValidPrimeCoalescenceCert27 p
      (frontierAGeneratedPrimeIntervalCert27 fuel p)

/-- Exact soundness and completeness of the interval Boolean checker. -/
theorem frontierAGeneratedPrimeIntervalCheck27_eq_true_iff
    (L U fuel : ℕ) :
    frontierAGeneratedPrimeIntervalCheck27 L U fuel = true ↔
      FrontierAGeneratedPrimeIntervalValid27 L U fuel := by
  simp [frontierAGeneratedPrimeIntervalCheck27,
    FrontierAGeneratedPrimeIntervalValid27,
    List.all_eq_true,
    frontierACheckPrimeCoalescenceCert27_eq_true_iff]

/-- An accepted interval checker provides its validity predicate. -/
theorem frontierAGeneratedPrimeIntervalValid27_of_check
    {L U fuel : ℕ}
    (hcheck : frontierAGeneratedPrimeIntervalCheck27 L U fuel = true) :
    FrontierAGeneratedPrimeIntervalValid27 L U fuel :=
  (frontierAGeneratedPrimeIntervalCheck27_eq_true_iff L U fuel).1 hcheck

/-- Every prime in an accepted interval reaches the fixed smaller prime `2`. -/
theorem frontierAPrime_reaches_two_of_intervalCheck
    {L U fuel p : ℕ}
    (hcheck : frontierAGeneratedPrimeIntervalCheck27 L U fuel = true)
    (hp : Nat.Prime p) (hpgt : 2 < p)
    (hL : L ≤ p) (hU : p ≤ U) :
    ∃ t : ℕ, iterate t p = 2 := by
  have hmem : p ∈ frontierAPrimeCoalescenceIntervalInputs27 L U := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨hL, hU⟩, hp⟩
    · exact hpgt
  have hvalid :=
    frontierAGeneratedPrimeIntervalValid27_of_check hcheck p hmem
  refine ⟨frontierAStepsToTwoFuel27 fuel p, ?_⟩
  simpa [frontierAGeneratedPrimeIntervalCert27, iterate] using hvalid.2.2

/-- Every prime in an accepted interval reaches `1`. -/
theorem frontierAPrime_reaches_one_of_intervalCheck
    {L U fuel p : ℕ}
    (hcheck : frontierAGeneratedPrimeIntervalCheck27 L U fuel = true)
    (hp : Nat.Prime p) (hpgt : 2 < p)
    (hL : L ≤ p) (hU : p ≤ U) : ReachesOne p := by
  obtain ⟨t, ht⟩ :=
    frontierAPrime_reaches_two_of_intervalCheck hcheck hp hpgt hL hU
  refine ⟨t + 1, ?_⟩
  rw [iterate_add_constructive27, ht]
  norm_num [iterate, step]

end AttackOnCollatz
