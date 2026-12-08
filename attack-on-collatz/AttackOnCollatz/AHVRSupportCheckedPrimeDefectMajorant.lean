import AttackOnCollatz.AHVRSupportNestedExecutableCertificates
import AttackOnCollatz.CertificateClosureCheckers

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Checked finite-state prime-defect majorants

The raw finite graph stores ranks and predecessor lists and is checked
exhaustively. The coverage structure keeps the two global mathematical
obligations explicit: unresolved states propagate and every unsupported prime
is captured by one of those states.
-/

/-- A checked raw finite graph with coverage yields strict prime coalescence
descent. -/
theorem primeCoalescenceDescent_of_checkedRawPrimeDefectMajorant
    {k : ℕ}
    (certificate : Certificate.CheckedRawPrimeDefectMajorant k) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_primeDefectMajorant certificate.toMajorant

/-- Extraction of the canonical proof-carrying prime-descent generator. -/
theorem nonempty_certificatePrimeDescent_of_checkedRawPrimeDefectMajorant
    {k : ℕ}
    (certificate : Certificate.CheckedRawPrimeDefectMajorant k) :
    Nonempty Certificate.PrimeDescentGenerator :=
  nonempty_certificatePrimeDescent_of_primeDefectMajorant certificate.toMajorant

/-- Extraction of the canonical Boolean-checked raw descent stream. -/
theorem nonempty_certificateCheckedRaw_of_checkedRawPrimeDefectMajorant
    {k : ℕ}
    (certificate : Certificate.CheckedRawPrimeDefectMajorant k) :
    Nonempty Certificate.CheckedRawPrimeDescentGenerator :=
  nonempty_certificateCheckedRaw_of_primeDefectMajorant certificate.toMajorant

/-- Extraction of a restriction-compatible tower of accepted finite raw
prime-coalescence batches. -/
theorem nonempty_nestedBatches_of_checkedRawPrimeDefectMajorant
    {k : ℕ}
    (certificate : Certificate.CheckedRawPrimeDefectMajorant k) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_nestedBatches_of_primeDefectMajorant certificate.toMajorant

/-- Literature-aligned prime-only closure from a checked finite defect graph
and its explicit coverage theorem. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_CHECKED_RAW_PRIME_DEFECT_MAJORANT
    {k : ℕ}
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (certificate : Certificate.CheckedRawPrimeDefectMajorant k) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_DEFECT_MAJORANT
    hMazur hVariance certificate.toMajorant

/-- The complete checked-raw constructive system implies ordinary Collatz via
the existing certificate kernel. -/
theorem PUBLISHED_ORDINARY_COLLATZ_OF_CHECKED_RAW_CONSTRUCTIVE_CLOSURE
    {k : ℕ}
    (system : Certificate.CheckedRawConstructiveClosure k) :
    PublishedOrdinaryCollatz :=
  publishedOrdinaryCollatz_iff_certificatePositiveCollatz.2
    (COLLATZ_A_TIER_CHECKED_RAW_CONSTRUCTIVE_CLOSURE system)

/-- Trivial one-state raw ranked graph used only for the converse existence
packaging. Its predecessor relation is empty. -/
def rawPrimeDefectGraphOne : Certificate.RawPrimeDefectGraph 1 where
  rank := fun _ => 0
  predecessors := fun _ => ∅

/-- The one-state empty predecessor graph passes the executable rank checker. -/
theorem rawPrimeDefectGraphOne_check :
    rawPrimeDefectGraphOne.check = true := by
  native_decide

/-- Package proposition-level prime coalescence as a checked one-state defect
majorant. All global content is concentrated in `coverage.captures`; therefore
this converse is an existence normalization, not an effective finite proof of
Collatz. -/
noncomputable def checkedRawPrimeDefectMajorantOneOfCoalescenceDescent
    (hDescent : PrimeCoalescenceDescent) :
    Certificate.CheckedRawPrimeDefectMajorant 1 where
  graph := rawPrimeDefectGraphOne
  checked := rawPrimeDefectGraphOne_check
  coverage :=
    { state := fun _ => 0
      defect := fun _ => False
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
        }⟩ }

/-- Strict prime coalescence is exactly inhabitation of the checked one-state
majorant interface. -/
theorem primeCoalescenceDescent_iff_nonempty_checkedRawPrimeDefectMajorantOne :
    PrimeCoalescenceDescent ↔
      Nonempty (Certificate.CheckedRawPrimeDefectMajorant 1) := by
  constructor
  · intro hDescent
    exact ⟨checkedRawPrimeDefectMajorantOneOfCoalescenceDescent hDescent⟩
  · rintro ⟨certificate⟩
    exact primeCoalescenceDescent_of_checkedRawPrimeDefectMajorant certificate

/-- Equivalent form allowing an arbitrary finite number of states. -/
theorem primeCoalescenceDescent_iff_exists_checkedRawPrimeDefectMajorant :
    PrimeCoalescenceDescent ↔
      ∃ k : ℕ, Nonempty (Certificate.CheckedRawPrimeDefectMajorant k) := by
  constructor
  · intro hDescent
    exact ⟨1, ⟨checkedRawPrimeDefectMajorantOneOfCoalescenceDescent hDescent⟩⟩
  · rintro ⟨k, ⟨certificate⟩⟩
    exact primeCoalescenceDescent_of_checkedRawPrimeDefectMajorant certificate

/-- Exact checked one-state majorant form of the Mazur/AHVR Collatz front door. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_RAW_PRIME_DEFECT_MAJORANT_ONE
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      Nonempty (Certificate.CheckedRawPrimeDefectMajorant 1) :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).trans
      primeCoalescenceDescent_iff_nonempty_checkedRawPrimeDefectMajorantOne

/-- Exact arbitrary-finite-state checked-majorant form. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_EXISTS_CHECKED_RAW_PRIME_DEFECT_MAJORANT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      ∃ k : ℕ, Nonempty (Certificate.CheckedRawPrimeDefectMajorant k) :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).trans
      primeCoalescenceDescent_iff_exists_checkedRawPrimeDefectMajorant

/-- Principal-sharp checked one-state majorant equivalence. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_CHECKED_RAW_PRIME_DEFECT_MAJORANT_ONE
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔
      Nonempty (Certificate.CheckedRawPrimeDefectMajorant 1) :=
  (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hSharp hBlocks hMazur).trans
      primeCoalescenceDescent_iff_nonempty_checkedRawPrimeDefectMajorantOne

end AttackOnCollatz
