import MMSMPhysical.LocalNative.Spine.Constructor
import MMSMPhysical.LocalNative.Spine.PeriodicTrace
import MMSMPhysical.LocalNative.Spine.AngularTrace

/-!
MMSMPhysical.LocalNative, PreLean r1.

The deterministic constructor uses explicit analytic inputs. The
stochastic statement keeps the specified law and the realized flow
profile. No stochastic hypothesis is used to construct a local arc.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative

open CXCore

/-- All five fields of the r5 target, uniformly in dimension, domain
and viscosity. The ingredients are explicit in Spine.Constructor. -/
def localAnalysis (F : Inputs) : CXCore.LocalAnalysis := F.localAnalysis

/-- The periodic lift realizes the original datum, with no analytic input. -/
theorem periodic_datum_charge {d : ℕ} (a : TorusCore d) :
    ENNReal.ofReal (‖periodicLift (periodicInput a)‖ ^ 2) =
      ModifiedNSE.Physical.charge (periodicInput a) :=
  periodic_charge_exact _ (periodic_admissible a)

theorem periodic_slice {d : ℕ} {a : ModifiedNSE.Physical.Field d} {ν H t : ℝ}
    {u : ModifiedNSE.Physical.Velocity d} {p : ModifiedNSE.Periodic.Pressure d}
    (sol : ModifiedNSE.Periodic.ClassicalOn ν a u p H) (ht : t ∈ Set.Ico (0 : ℝ) H) :
    ENNReal.ofReal (‖periodicLift (u t)‖ ^ 2) = ModifiedNSE.Physical.charge (u t) ∧
    ∀ v, ModifiedNSE.Periodic.Admissible v → periodicLift v = periodicLift (u t) → v = u t :=
  ⟨periodic_charge_exact _ (admissible_at sol ht),
    fun _ hv he => periodic_injective hv (admissible_at sol ht) he⟩

/-- Finite charge comes from the actual smooth evolution's window bound.
The divergence and first derivative tests are local to the given slice. -/
theorem whole_slice {d : ℕ} (hd : 2 ≤ d) {ν t : ℝ} {τ : ℝ≥0∞}
    {a : ModifiedNSE.Euclidean.Datum d} {u : ModifiedNSE.Euclidean.Velocity d}
    {p : ModifiedNSE.Euclidean.Pressure d}
    (sol : ModifiedNSE.Euclidean.Evolution ν a u p τ)
    (ht : ModifiedNSE.Euclidean.Active τ t)
    (hD : AttackOnStokes.Bridges.EuclideanSobolev.divergence
      (Angular.input (u t) (sol.finite_slices t ht)) = 0)
    (h₁ : Angular.first (u t) (sol.finite_slices t ht)) :
    ENNReal.ofReal (‖angularLift (u t)‖ ^ 2) = ModifiedNSE.Euclidean.fieldCharge (u t) := by
  obtain ⟨K,hK,le⟩ := sol.charge_compact t ht.1 ht.2
  exact (Angular.native hd _ (sol.finite_slices t ht)
    ((le t ⟨ht.1,le_rfl⟩).trans_lt hK) hD h₁).2

/-- Launch has no dependency on the pressure-normalization estimates
for arbitrary competitors. -/
theorem start (P : ProductBounds) (E : ∀ i ν, Cases P.products i ν)
    (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) :
    ∃ H : ℝ, 0 < H ∧ ∃ u p, Solves i ν a u p H :=
  (P.products.heat i ν).start (readCases P.products E i ν) a

variable (F : Inputs)

theorem trace (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    ((localAnalysis F).selected i ν).admitted = Regular i ν :=
  (localAnalysis F).trace_eq i ν

theorem finite_action (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) (a : Data i) :
    (profile (localAnalysis F).nativeFlows i ν).action ν n a ≠ ∞ ↔
      ((n + 1 : ℕ) : ℝ≥0∞) < duration i ν a :=
  (localAnalysis F).finite_action i ν n a

theorem equivalence (L : Laws) :
    MMSM.MMSM Data (law L) (localAnalysis F).selected ↔
      CX_quantum_exclusion Data (law L) (profile (localAnalysis F).nativeFlows) :=
  (localAnalysis F).equivalence L

/-- The sole probabilistic premise is CX for the same realized profile.
F is a separate deterministic input. -/
theorem main (L : Laws)
    (cx : CX_quantum_exclusion Data (law L) (profile (localAnalysis F).nativeFlows)) :
    MMSM.MMSM Data (law L) (localAnalysis F).selected :=
  CXCore.main L (localAnalysis F) cx

end MMSMPhysical.LocalNative
end
