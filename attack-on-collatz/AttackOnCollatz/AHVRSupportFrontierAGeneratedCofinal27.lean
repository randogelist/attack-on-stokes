import AttackOnCollatz.AHVRSupportFrontierAGeneratedSchedule27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Cofinal generated finite checks

Because the generated checker is downward closed in the prime cutoff, it is
not necessary to assume a successful batch separately at every cutoff.  It is
exactly enough that successful generated batches occur at arbitrarily large
cutoffs, with fuel allowed to depend on the selected cutoff.
-/

/-- Successful fixed-`2` generated finite checks occur at arbitrarily large
prime cutoffs. -/
def CofinalGeneratedPrimeBatchChecks27 : Prop :=
  ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ ∃ fuel : ℕ,
    (frontierAGeneratedPrimeCoalescenceBatch27 X fuel).check = true

/-- The all-cutoff generated family trivially supplies cofinal checks. -/
theorem cofinalGeneratedPrimeBatchChecks27_of_batchFamily
    (hFamily : FrontierAGeneratedPrimeCoalescenceBatchFamily27) :
    CofinalGeneratedPrimeBatchChecks27 := by
  intro X₀
  obtain ⟨fuel, hcheck⟩ := hFamily X₀
  exact ⟨X₀, le_rfl, fuel, hcheck⟩

/-- Cofinal generated checks fill every smaller cutoff by monotonicity. -/
theorem generatedPrimeBatchFamily27_of_cofinalChecks
    (hCofinal : CofinalGeneratedPrimeBatchChecks27) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 := by
  intro X₀
  obtain ⟨X, hX, fuel, hcheck⟩ := hCofinal X₀
  exact ⟨fuel,
    frontierAGeneratedPrimeCoalescenceBatch27_check_mono hX hcheck⟩

/-- Arbitrarily large successful generated checks are exactly the all-cutoff
fixed-`2` generated family. -/
theorem COFINAL_GENERATED_PRIME_BATCH_CHECKS_IFF_BATCH_FAMILY_27 :
    CofinalGeneratedPrimeBatchChecks27 ↔
      FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  ⟨generatedPrimeBatchFamily27_of_cofinalChecks,
    cofinalGeneratedPrimeBatchChecks27_of_batchFamily⟩

/-- Prime-start Collatz is exactly cofinal success of the generated finite
checker. -/
theorem FRONTIER_A_PRIME_SUPPORT_IFF_COFINAL_GENERATED_BATCH_CHECKS_27 :
    FrontierAPrimeSupportCollatz27 ↔
      CofinalGeneratedPrimeBatchChecks27 :=
  FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY.trans
    COFINAL_GENERATED_PRIME_BATCH_CHECKS_IFF_BATCH_FAMILY_27.symm

/-- Full shortcut Collatz supplies successful generated checks at arbitrarily
large prime cutoffs. -/
theorem cofinalGeneratedPrimeBatchChecks27_of_collatzConjecture
    (hCollatz : CollatzConjecture) :
    CofinalGeneratedPrimeBatchChecks27 :=
  cofinalGeneratedPrimeBatchChecks27_of_batchFamily
    (generatedPrimeBatchFamily27_of_collatzConjecture hCollatz)

/-- Under the explicit AHVRPNT/Mazur inputs, published ordinary Collatz is
exactly cofinal success of the generated finite checker. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_GENERATED_BATCH_CHECKS_27
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔ CofinalGeneratedPrimeBatchChecks27 :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_GENERATED_FRONTIER_A_BATCH_FAMILY
    hMazur hVariance).trans
      COFINAL_GENERATED_PRIME_BATCH_CHECKS_IFF_BATCH_FAMILY_27.symm

end AttackOnCollatz
