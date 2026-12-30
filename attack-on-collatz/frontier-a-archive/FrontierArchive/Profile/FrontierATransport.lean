import FrontierArchive.Profile.FrontierAProof

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology

/-!
# Frontier A transport bridge

This module isolates the single quantitative arithmetic transport statement
still missing between the already-proved sparse/heavy cylinder estimates and
the actual square-root restart failure layers.

The geometric term

  2^10 * (6561/8192)^s

is the normalized slope-bad bound already obtained by the heavy-prefix / phase
budget analysis.  The additional `error s / H(N+1)` term deliberately keeps a
finite exceptional prefix visible.  It is not silently discarded.

No theorem below constructs a transport certificate.  The point is to prove
that *if* the actual failure layers satisfy this one uniform finite-error
transport inequality, then Frontier A follows with no further research input.
Binding Mazur afterwards gives ordinary Collatz.
-/

namespace CollatzFrontierATransport

open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin
open CollatzFrontierA

/-- Geometric density envelope furnished by the heavy-prefix slope count. -/
def slopeGeometricBound (s : ℕ) : ℝ :=
  (2 : ℝ) ^ 10 * (((6561 : ℝ) / 8192) ^ s)

theorem SLOPE_GEOMETRIC_BOUND_NONNEG (s : ℕ) :
    0 ≤ slopeGeometricBound s := by
  unfold slopeGeometricBound
  positivity

/-- The finite heavy/slope envelope is genuinely subcritical. -/
theorem SLOPE_GEOMETRIC_BOUND_TENDSTO_ZERO :
    Tendsto slopeGeometricBound atTop (𝓝 0) := by
  have hpow :
      Tendsto (fun s : ℕ => (((6561 : ℝ) / 8192) ^ s)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold slopeGeometricBound
  simpa only [mul_zero] using hpow.const_mul ((2 : ℝ) ^ 10)

/--
The exact remaining arithmetic certificate.

For every cylinder resolution `s`, one finite error constant is allowed.  The
same bound must then hold simultaneously for every actual failure layer
`k < K N` at every cutoff `N`.

The finite error is divided by the actual harmonic normalizer.  This is the
correct place for all finite cylinder exceptions, boundary blocks, and other
fixed-at-resolution losses.  The certificate does *not* assume Frontier A or
Collatz.
-/
structure FrontierATransportCertificate where
  error : ℕ → ℝ
  error_nonneg : ∀ s : ℕ, 0 ≤ error s
  layer_bound : ∀ s N k : ℕ, k < K N →
    layerMass N k ≤
      slopeGeometricBound s + error s / DaggerMazur.H (N + 1)

/-- A transport certificate discharges Frontier A itself.  No Mazur theorem is
used in this implication. -/
theorem TRANSPORT_CERTIFICATE_IMPLIES_FRONTIER_A
    (C : FrontierATransportCertificate) : FrontierA := by
  intro ε hε N₀
  have hHalf : 0 < ε / 2 := by linarith
  have hSmallEventually :
      ∀ᶠ s : ℕ in atTop, slopeGeometricBound s < ε / 2 :=
    SLOPE_GEOMETRIC_BOUND_TENDSTO_ZERO.eventually (eventually_lt_nhds hHalf)
  rcases eventually_atTop.1 hSmallEventually with ⟨S, hS⟩
  let s : ℕ := S
  have hSlope : slopeGeometricBound s < ε / 2 := hS s (by simp [s])
  rcases HARMONIC_ERROR_EVENTUALLY_SMALL (C.error s) (ε / 2) hHalf with
    ⟨NErr, hErr⟩
  let N : ℕ := max N₀ (max NErr 1)
  have hNN₀ : N₀ ≤ N := by
    dsimp [N]
    omega
  have hNErr : NErr ≤ N := by
    dsimp [N]
    omega
  have hErrSmall : C.error s / DaggerMazur.H (N + 1) < ε / 2 :=
    hErr N hNErr
  let t : ℝ := slopeGeometricBound s + C.error s / DaggerMazur.H (N + 1)
  have htNonneg : 0 ≤ t := by
    dsimp [t]
    exact add_nonneg (SLOPE_GEOMETRIC_BOUND_NONNEG s)
      (div_nonneg (C.error_nonneg s) (DaggerMazur.H_nonneg (N + 1)))
  have hLayers : ∀ k : ℕ, k < K N → layerMass N k ≤ t := by
    intro k hk
    simpa only [t] using C.layer_bound s N k hk
  have hMax : layerMax N ≤ t :=
    (LAYER_MAX_LE_IFF N t).2 ⟨htNonneg, hLayers⟩
  have htSmall : t < ε := by
    dsimp [t]
    linarith
  exact ⟨N, hNN₀, lt_of_le_of_lt hMax htSmall⟩

/-- Once the transport certificate is constructed, the already-compiled
Frontier-A/Mazur chain gives ordinary Collatz. -/
theorem TRANSPORT_CERTIFICATE_MAZUR_IMPLIES_COLLATZ
    (C : FrontierATransportCertificate) : CollatzBrutalChain.Collatz := by
  exact MAZUR_FRONTIER_A_IMPLIES_COLLATZ
    (TRANSPORT_CERTIFICATE_IMPLIES_FRONTIER_A C)

/-- Publication-facing factorization of the remaining problem: construct the
transport certificate; all later steps are already proved. -/
theorem TRANSPORT_CERTIFICATE_IMPLIES_MAZUR_FRONTIER_EQUIVALENCE
    (C : FrontierATransportCertificate) :
    FrontierA ∧ CollatzBrutalChain.Collatz := by
  have hF := TRANSPORT_CERTIFICATE_IMPLIES_FRONTIER_A C
  exact ⟨hF, MAZUR_FRONTIER_A_IMPLIES_COLLATZ hF⟩

end CollatzFrontierATransport
