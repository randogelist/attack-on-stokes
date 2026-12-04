import StrongMeasuremanPhysicalData
import StrongMeasuremanHalfLineResponse

/-! # The half-line Stokes coordinate of an ordinary periodic orbit

The physical force lies in unweighted Bochner L² on the full half-line.
After viscosity normalization it restricts to the second graph coordinate
on every integer window, which also determines it uniquely.
-/

namespace StrongMeasureman.PhysicalCoordinate

open AttackOnStokes.Bridges SingularClosure MeasureTheory Set TorusHorizonResponse

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ν : ℝ} {a : Field} {u : SingularClosure.Velocity} {p : Pressure}

/-- Original half-order trace and viscosity-normalized physical forcing. -/
def ofOrbit (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) : Coordinate :=
  (PhysicalData.initial a (PhysicalData.smooth_initial H),
    (Real.sqrt ν)⁻¹ • (PhysicalForce.force_memLp_halfLine hν H).toLp (PhysicalForce.force H))

/-- The second coordinate is represented on the entire half-line by the
normalized negative projected convection of the supplied physical orbit. -/
theorem forcing_ae (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    ⇑(ofOrbit hν H).2 =ᵐ[volume.restrict (Ici (0 : ℝ))]
      fun t => (Real.sqrt ν)⁻¹ • PhysicalForce.force H t := by
  let hf := PhysicalForce.force_memLp_halfLine hν H
  filter_upwards [Lp.coeFn_smul (Real.sqrt ν)⁻¹ (hf.toLp (PhysicalForce.force H)),
    hf.coeFn_toLp] with t hs ht
  exact hs.trans (congrArg (fun z : StokesSpectrum.H PhysicalChart.M => (Real.sqrt ν)⁻¹ • z) ht)

/-- Restriction recovers the orbit's actual M4.2T graph data. -/
theorem matchesWindow (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) (n : ℕ) :
    MatchesWindow (ofOrbit hν H) n (PhysicalData.orbitData hν H (horizon n)) := by
  refine ⟨rfl, ?_⟩
  have hr : volume.restrict (GlobalForcing.window n) ≤ volume.restrict (Ici (0 : ℝ)) :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  exact ((forcing_ae hν H).filter_mono (ae_mono hr)).trans
    (PhysicalData.orbitData_force_ae hν H (horizon n)).symm

/-- All integer restrictions fix the trace and the entire half-line L² class. -/
theorem eq_of_matches (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) (z : Coordinate)
    (hz : ∀ n, MatchesWindow z n (PhysicalData.orbitData hν H (horizon n))) :
    z = ofOrbit hν H := by
  apply Prod.ext
  · exact (hz 0).1.symm.trans (matchesWindow hν H 0).1
  · apply Lp.ext
    exact GlobalForcing.ae_of_windows fun n => (hz n).2.trans (matchesWindow hν H n).2.symm

/-- Squared graph energy in half-line coordinates retains the physical viscosity factor. -/
theorem energy (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    ‖(ofOrbit hν H).1‖ ^ 2 + ‖(ofOrbit hν H).2‖ ^ 2 =
      ‖PhysicalData.initial a (PhysicalData.smooth_initial H)‖ ^ 2 +
        ‖(PhysicalForce.force_memLp_halfLine hν H).toLp (PhysicalForce.force H)‖ ^ 2 / ν := by
  dsimp only [ofOrbit]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt hν.le, div_eq_inv_mul]

end

end StrongMeasureman.PhysicalCoordinate
