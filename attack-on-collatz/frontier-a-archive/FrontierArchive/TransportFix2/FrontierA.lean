import FrontierArchive.Transport.Collatz
import FrontierArchive.TransportFix2.FrontierTransport

set_option autoImplicit false

/-!
# File 2 — What we do: actual Frontier A

This file exposes the actual restart-failure profile and the direct transport
criteria.  There is no Mazur theorem and no research axiom in this file.
-/

noncomputable section

namespace CollatzFrontierA

open CollatzActualProfile
open CollatzDirectBasin
open CollatzHardFrontier
open CollatzFrontierTransport

abbrev FrontierA : Prop := CollatzActualProfile.ActualFrontier
abbrev MazurPredecessorDensity : Prop := CollatzProblem.MazurPredecessorDensity
abbrev layerMass : ℕ → ℕ → ℝ := CollatzActualProfile.layerMass
abbrev layerMax : ℕ → ℝ := CollatzActualProfile.layerMax
abbrev K : ℕ → ℕ := CollatzActualProfile.K
abbrev basinMass : ℕ → ℕ → ℝ := CollatzDirectBasin.basinMass
abbrev basinCoefficient : ℕ → ℝ := CollatzDirectBasin.basinCoefficient

/-- Direct fixed-target basin estimate in terms of the true actual layer max. -/
theorem STEP4_DIRECT_BASIN_UPPER_BOUND
    {c : ℕ} (hc : CollatzProblem.Bad c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinMass c N ≤
      (M : ℝ) * layerMax N +
      basinCoefficient c * (1 / 2 : ℝ) ^ M +
      1 / DaggerMazur.H (N + 1) := by
  exact CollatzDirectBasin.DIRECT_BASIN_TERMINAL_BOUND hc N M hN hM

/-- Positive lower density in a fixed bad basin forces an eventual positive
floor for the actual layer maximum. -/
theorem STEP5_BAD_TARGET_FORCES_POSITIVE_LAYER_FLOOR
    {c : ℕ} (hc : CollatzProblem.Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (CollatzProblem.Predecessor c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N := by
  exact CollatzDirectBasin.BAD_BASIN_FORCES_LAYER_FLOOR hc hDensity

/-- Existing general majorant certificate. -/
structure FrontierMajorantCertificate where
  U : ℕ → ℕ → ℝ
  sound : ActualLayerMajorant U
  cofinalSmall : CofinalDyadicMajorant U

theorem FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A
    (cert : FrontierMajorantCertificate) : FrontierA := by
  exact CollatzHardFrontier.SOUND_MAJORANT_DISCHARGES_FRONTIER
    cert.U cert.sound cert.cofinalSmall

/-- New exact arithmetic split: fixed finite depths eventually small. -/
abbrev FixedLayerEventuallySmall : Prop :=
  CollatzFrontierTransport.FixedLayerEventuallySmall

/-- New exact arithmetic split: one common geometric bound for every depth. -/
abbrev UniformGeometricLayerEnvelope (C ρ : ℝ) : Prop :=
  CollatzFrontierTransport.UniformGeometricLayerEnvelope C ρ

abbrev UniformDeepLayerSmall : Prop :=
  CollatzFrontierTransport.UniformDeepLayerSmall

abbrev CofinalDeepLayerSmall : Prop :=
  CollatzFrontierTransport.CofinalDeepLayerSmall

abbrev GeometricFrontierTransportCertificate :=
  CollatzFrontierTransport.GeometricFrontierTransportCertificate

/-- Sharp load-bearing reduction: low finite depths persistently small plus a
cofinally small deep tail prove the actual `layerMax` Frontier A predicate. -/
theorem LOW_HIGH_COFINAL_TRANSPORT_IMPLIES_FRONTIER_A
    (hFixed : FixedLayerEventuallySmall)
    (hDeep : CofinalDeepLayerSmall) : FrontierA := by
  exact CollatzFrontierTransport.LOW_HIGH_COFINAL_TRANSPORT_IMPLIES_ACTUAL_FRONTIER
    hFixed hDeep

/-- Strong all-cutoff deep control is a convenient sufficient specialization. -/
theorem LOW_HIGH_TRANSPORT_IMPLIES_FRONTIER_A
    (hFixed : FixedLayerEventuallySmall)
    (hDeep : UniformDeepLayerSmall) : FrontierA := by
  exact CollatzFrontierTransport.LOW_HIGH_TRANSPORT_IMPLIES_ACTUAL_FRONTIER
    hFixed hDeep

theorem GEOMETRIC_TRANSPORT_CERTIFICATE_IMPLIES_FRONTIER_A
    (cert : GeometricFrontierTransportCertificate) : FrontierA := by
  exact CollatzFrontierTransport.GEOMETRIC_TRANSPORT_CERTIFICATE_IMPLIES_ACTUAL_FRONTIER cert

end CollatzFrontierA
