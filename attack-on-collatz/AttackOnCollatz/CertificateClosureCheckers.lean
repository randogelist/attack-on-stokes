import AttackOnCollatz.CertificateClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz
namespace Certificate

/-- Finite data for the ranked part of a prime-defect majorant.

The state count is carried by the type `Fin k`. The only executable condition
is that every listed predecessor has strictly smaller natural rank. -/
structure RawPrimeDefectGraph (k : ℕ) where
  rank : Fin k → ℕ
  predecessors : Fin k → Finset (Fin k)

/-- Semantic statement checked by `RawPrimeDefectGraph.check`. -/
def RawPrimeDefectGraph.Valid {k : ℕ}
    (graph : RawPrimeDefectGraph k) : Prop :=
  ∀ i j, j ∈ graph.predecessors i → graph.rank j < graph.rank i

/-- Executable exhaustive check over the finite state type. -/
def RawPrimeDefectGraph.check {k : ℕ}
    (graph : RawPrimeDefectGraph k) : Bool :=
  decide graph.Valid

/-- The Boolean rank-table check is sound. -/
theorem RawPrimeDefectGraph.check_sound {k : ℕ}
    (graph : RawPrimeDefectGraph k)
    (hcheck : graph.check = true) : graph.Valid := by
  exact of_decide_eq_true
    (by simpa [RawPrimeDefectGraph.check] using hcheck)

/-- Proof-carrying coverage for a raw finite graph.

The finite rank inequalities are checked executable data. `propagates` and
`captures` remain the mathematical coverage obligations connecting that data
to actual unsupported primes. -/
structure PrimeDefectCoverage {k : ℕ}
    (graph : RawPrimeDefectGraph k) where
  state : ℕ → Fin k
  defect : Fin k → Prop
  propagates :
    ∀ i, defect i → ∃ j, j ∈ graph.predecessors i ∧ defect j
  captures :
    ∀ p : ℕ, Nat.Prime p → 2 < p →
      ¬ Nonempty (PrimeDescentCert p) →
      defect (state p)

/-- Untrusted rank/predecessor arrays together with one successful Boolean
check and the separate coverage theorem. -/
structure CheckedRawPrimeDefectMajorant (k : ℕ) where
  graph : RawPrimeDefectGraph k
  checked : graph.check = true
  coverage : PrimeDefectCoverage graph

/-- Lift checked raw arrays into the proof-carrying majorant consumed by the
constructive Collatz closure. -/
def CheckedRawPrimeDefectMajorant.toMajorant {k : ℕ}
    (certificate : CheckedRawPrimeDefectMajorant k) :
    PrimeDefectMajorant k where
  state := certificate.coverage.state
  rank := certificate.graph.rank
  predecessors := certificate.graph.predecessors
  defect := certificate.coverage.defect
  decreases := by
    exact RawPrimeDefectGraph.check_sound certificate.graph certificate.checked
  propagates := certificate.coverage.propagates
  captures := certificate.coverage.captures

/-- The existing raw basin-prime stream is already the checked finite output
format required after an effective AHVR selector has located a witness. -/
abbrev CheckedRawEffectiveAHVRPNTBasinPrime : Type :=
  CheckedRawBasinPrimeGenerator

/-- Full data-oriented constructive input. External programs may emit both
raw components; only the checker equations and proof-carrying coverage are
trusted by the closure theorem. -/
structure CheckedRawConstructiveClosure (k : ℕ) where
  basin : CheckedRawEffectiveAHVRPNTBasinPrime
  defect : CheckedRawPrimeDefectMajorant k

end Certificate

/-- Data-oriented root endpoint for checked basin witnesses and checked finite
rank/predecessor arrays. -/
theorem COLLATZ_FROM_CHECKED_RAW_BASIN_AND_PRIME_DEFECT_GRAPH
    {k : ℕ}
    (basin : Certificate.CheckedRawEffectiveAHVRPNTBasinPrime)
    (defect : Certificate.CheckedRawPrimeDefectMajorant k) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_BASIN_PRIMES_AND_PRIME_DEFECT_MAJORANT
    (Certificate.CheckedRawBasinPrimeGenerator.toGenerator basin)
    (Certificate.CheckedRawPrimeDefectMajorant.toMajorant defect)

/-- Frozen checked-raw front door for the constructive certificate program. -/
theorem COLLATZ_A_TIER_CHECKED_RAW_CONSTRUCTIVE_CLOSURE
    {k : ℕ}
    (system : Certificate.CheckedRawConstructiveClosure k) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_CHECKED_RAW_BASIN_AND_PRIME_DEFECT_GRAPH
    system.basin system.defect

end AttackOnCollatz
