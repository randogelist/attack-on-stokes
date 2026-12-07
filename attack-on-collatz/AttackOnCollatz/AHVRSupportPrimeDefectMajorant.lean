import AttackOnCollatz.AHVRSupportCofinalExecutableCertificates
import AttackOnCollatz.PrimeDefectMajorant

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Finite-state prime-defect majorant front door

The repository's finite-state `PrimeDefectMajorant` eliminates unsupported
prime-descent states by strict natural-valued rank descent. This module connects
that kernel to the AHVR/Mazur prime-support spine, the canonical checked raw
certificate stream, and the executable finite-batch front doors.

The converse construction uses a one-state majorant whose `captures` field
contains the proposition-level prime-coalescence statement. It establishes an
exact existence equivalence, but it does not claim that the one-state majorant
is an effective finite proof of the global capture condition.
-/

/-- Any finite-state prime-defect majorant supplies strict prime coalescence
descent. -/
theorem primeCoalescenceDescent_of_primeDefectMajorant
    {k : ℕ} (majorant : Certificate.PrimeDefectMajorant k) :
    PrimeCoalescenceDescent := by
  intro p hp hpgt
  let cert : Certificate.PrimeDescentCert p :=
    majorant.toPrimeDescentGenerator p hp hpgt
  exact ⟨cert.q, cert.prime_q, cert.smaller,
    cert.pSteps, cert.qSteps, cert.meet⟩

/-- Proposition-level prime coalescence can be packaged as a one-state defect
majorant. The global content is concentrated in `captures`; the remaining
finite-state fields are vacuous. -/
noncomputable def primeDefectMajorantOneOfCoalescenceDescent
    (hDescent : PrimeCoalescenceDescent) :
    Certificate.PrimeDefectMajorant 1 where
  state := fun _ => 0
  rank := fun _ => 0
  predecessors := fun _ => ∅
  defect := fun _ => False
  decreases := by
    intro i j hj
    simp at hj
  propagates := by
    intro i hi
    contradiction
  captures := by
    intro p hp hpgt hnone
    exfalso
    apply hnone
    obtain ⟨q, hqPrime, hqLt, r, s, hMeet⟩ :=
      hDescent p hp hpgt
    exact ⟨{
      q := q
      prime_q := hqPrime
      smaller := hqLt
      pSteps := r
      qSteps := s
      meet := hMeet
    }⟩

/-- Strict prime coalescence is exactly inhabitation of the one-state
prime-defect-majorant type. -/
theorem primeCoalescenceDescent_iff_nonempty_primeDefectMajorantOne :
    PrimeCoalescenceDescent ↔
      Nonempty (Certificate.PrimeDefectMajorant 1) := by
  constructor
  · intro hDescent
    exact ⟨primeDefectMajorantOneOfCoalescenceDescent hDescent⟩
  · rintro ⟨majorant⟩
    exact primeCoalescenceDescent_of_primeDefectMajorant majorant

/-- Equivalent formulation allowing an arbitrary finite state cardinality. -/
theorem primeCoalescenceDescent_iff_exists_primeDefectMajorant :
    PrimeCoalescenceDescent ↔
      ∃ k : ℕ, Nonempty (Certificate.PrimeDefectMajorant k) := by
  constructor
  · intro hDescent
    exact ⟨1, ⟨primeDefectMajorantOneOfCoalescenceDescent hDescent⟩⟩
  · rintro ⟨k, ⟨majorant⟩⟩
    exact primeCoalescenceDescent_of_primeDefectMajorant majorant

/-- A finite-state majorant supplies the canonical proof-carrying prime descent
generator. -/
theorem nonempty_certificatePrimeDescent_of_primeDefectMajorant
    {k : ℕ} (majorant : Certificate.PrimeDefectMajorant k) :
    Nonempty Certificate.PrimeDescentGenerator :=
  ⟨majorant.toPrimeDescentGenerator⟩

/-- A finite-state majorant also supplies a canonical Boolean-checked raw
descent stream. -/
theorem nonempty_certificateCheckedRaw_of_primeDefectMajorant
    {k : ℕ} (majorant : Certificate.PrimeDefectMajorant k) :
    Nonempty Certificate.CheckedRawPrimeDescentGenerator :=
  nonempty_certificateGenerator_iff_checkedRaw.mp
    (nonempty_certificatePrimeDescent_of_primeDefectMajorant majorant)

/-- Extraction of an accepted executable finite-batch family. -/
theorem nonempty_checkedBatchFamily_of_primeDefectMajorant
    {k : ℕ} (majorant : Certificate.PrimeDefectMajorant k) :
    Nonempty CheckedRawPrimeCoalescenceBatchFamily :=
  nonempty_certificateCheckedRaw_iff_checkedBatchFamily.mp
    (nonempty_certificateCheckedRaw_of_primeDefectMajorant majorant)

/-- Extraction of accepted finite batches at arbitrarily large cutoffs. -/
theorem cofinalCheckedBatches_of_primeDefectMajorant
    {k : ℕ} (majorant : Certificate.PrimeDefectMajorant k) :
    CofinalCheckedPrimeCoalescenceBatches :=
  nonempty_checkedBatchFamily_iff_cofinalCheckedBatches.mp
    (nonempty_checkedBatchFamily_of_primeDefectMajorant majorant)

/-- Extraction of a cofinal sequence of accepted finite raw batches. -/
theorem nonempty_cofinalBatchSequence_of_primeDefectMajorant
    {k : ℕ} (majorant : Certificate.PrimeDefectMajorant k) :
    Nonempty CheckedRawPrimeCoalescenceCofinalSequence :=
  cofinalCheckedBatches_iff_nonempty_sequence.mp
    (cofinalCheckedBatches_of_primeDefectMajorant majorant)

/-- Literature-aligned closure from any finite-state prime-defect majorant. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_DEFECT_MAJORANT
    {k : ℕ}
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (majorant : Certificate.PrimeDefectMajorant k) :
    PublishedOrdinaryCollatz :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).2
      (primeCoalescenceDescent_of_primeDefectMajorant majorant)

/-- Exact one-state finite-majorant form of the Mazur/AHVR Collatz front door. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_DEFECT_MAJORANT_ONE
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      Nonempty (Certificate.PrimeDefectMajorant 1) :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).trans
      primeCoalescenceDescent_iff_nonempty_primeDefectMajorantOne

/-- Exact arbitrary-finite-state form. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_EXISTS_PRIME_DEFECT_MAJORANT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      ∃ k : ℕ, Nonempty (Certificate.PrimeDefectMajorant k) :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).trans
      primeCoalescenceDescent_iff_exists_primeDefectMajorant

/-- Principal-sharp one-state finite-majorant equivalence. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_DEFECT_MAJORANT_ONE
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔
      Nonempty (Certificate.PrimeDefectMajorant 1) :=
  (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hSharp hBlocks hMazur).trans
      primeCoalescenceDescent_iff_nonempty_primeDefectMajorantOne

end AttackOnCollatz
