import CInfSmall.Endpoints
import CInfSmall.TimeCalculus

/-!
Deterministic assembly. This file proves the exact implication from the
explicit analytic endpoint package to the actual physical root.
It does not construct an inhabitant of AnalyticEndpoints.
-/

set_option autoImplicit false
set_option Elab.async true

open Set MeasureTheory
open scoped ENNReal

namespace CInfSmall
noncomputable section

open H12CriticalTrilinearCompiler
open NSEPhysicalLpDataConstruction
open PeriodicStrongSliceToRawPhysicalFields
open PeriodicHhalfL3ComponentCompiler

theorem global_evolution_of_infinite_horizon
    {ν : ℝ} {u0 : Field} (F : MaximalFlow ν u0)
    (hglobal : F.horizon = ⊤) : GlobalEvolution ν u0 F.u F.p := by
  intro T hT
  apply F.classical T hT
  simp [hglobal]

theorem physical_critical_energy_bound
    {ν C3 C6 : ℝ} {u0 : Field} {F : MaximalFlow ν u0}
    (P : PhysicalData F) (S : SobolevData P C3 C6)
    (t : ℝ) (ht : F.Active t) :
    P.L t + ν * F.D t ^ 2 ≤ C3 ^ 3 * F.E t * F.D t ^ 2 := by
  have htri := critical_trilinear_of_scalarEndpoint
    (P.slice t ht) (F.E t) (F.D t) (F.E_nonneg t) (F.D_nonneg t)
    (S.scalar t ht)
  have hc : criticalConstant (toPeriodicHhalfL3 (S.scalar t ht)) = C3 ^ 3 := by
    change (compiledConstant (S.scalar t ht)) ^ 3 = C3 ^ 3
    rw [S.constant_eq t ht]
  calc
    P.L t + ν * F.D t ^ 2
        ≤ criticalConstant (toPeriodicHhalfL3 (S.scalar t ht)) *
            F.E t * F.D t ^ 2 :=
      (P.energy_pairing t ht).trans htri
    _ = C3 ^ 3 * F.E t * F.D t ^ 2 :=
      congrArg (fun c : ℝ => c * F.E t * F.D t ^ 2) hc

theorem flow_first_exit_integrated
    {ν C3 C6 : ℝ} {u0 : Field} {F : MaximalFlow ν u0}
    (hν : 0 < ν) (hC3 : 0 < C3)
    (P : PhysicalData F) (S : SobolevData P C3 C6)
    (hsmall : criticalNorm u0 < ν / (8 * C3 ^ 3))
    {T : ℝ} (hT : F.Active T) :
    ∀ t ∈ Icc 0 T, F.E t ≤ F.E 0 ∧
      F.E t ^ 2 + (3 * ν / 2) * (∫ s in (0 : ℝ)..t, F.D s ^ 2)
        ≤ F.E 0 ^ 2 := by
  have hE0 : F.E 0 = criticalNorm u0 := by
    change criticalNorm (F.u 0) = criticalNorm u0
    rw [F.initial]
  apply TimeCalculus.critical_first_exit_integrated hν (pow_pos hC3 3)
    (P.E_continuous T hT) (P.D_continuous T hT) (P.L_continuous T hT)
    (fun t _ => F.E_nonneg t) (fun t _ => F.D_nonneg t)
    (P.critical_derivative T hT)
    (fun t ht => physical_critical_energy_bound P S t (F.active_of_mem_Icc hT ht))
  change F.E 0 < ν / (8 * C3 ^ 3)
  rw [hE0]
  exact hsmall

theorem flow_serrin46_bound
    {ν C3 C6 : ℝ} {u0 : Field} {F : MaximalFlow ν u0}
    (hν : 0 < ν) (hC3 : 0 < C3)
    (P : PhysicalData F) (S : SobolevData P C3 C6)
    (hsmall : criticalNorm u0 < ν / (8 * C3 ^ 3))
    {T : ℝ} (hT : F.Active T) :
    (∫ t in (0 : ℝ)..T, F.serrinDensity t) ≤
      (2 * C6 ^ 4 * F.E 0 ^ 4) / (3 * ν) := by
  have hcontrol := flow_first_exit_integrated hν hC3 P S hsmall hT
  have hDsquare : ContinuousOn (fun t => F.D t ^ 2) (Icc 0 T) :=
    (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).comp_continuousOn' (P.D_continuous T hT)
  exact TimeCalculus.dissipation_to_serrin46 hν hT.1
    (fun t _ => F.E_nonneg t) (fun t ht => (hcontrol t ht).1)
    (ContinuousOn.intervalIntegrable_of_Icc hT.1 hDsquare)
    (S.serrin_integrable T hT)
    (fun t ht => S.serrin_pointwise t (F.active_of_mem_Icc hT ht))
    (hcontrol T ⟨hT.1, le_rfl⟩).2

theorem flow_finite_serrin_control
    {ν C3 C6 : ℝ} {u0 : Field} {F : MaximalFlow ν u0}
    (hν : 0 < ν) (hC3 : 0 < C3)
    (P : PhysicalData F) (S : SobolevData P C3 C6)
    (hsmall : criticalNorm u0 < ν / (8 * C3 ^ 3)) :
    FiniteSerrinControl F := by
  refine ⟨S.l6_membership, S.serrin_integrable,
    (2 * C6 ^ 4 * F.E 0 ^ 4) / (3 * ν), ?_⟩
  intro T hT
  exact flow_serrin46_bound hν hC3 P S hsmall hT

end
end CInfSmall
