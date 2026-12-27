import MMSMPhysical.Spine.Carrier
import MMSMPhysical.Spine.Law
import MMSMPhysical.Spine.Continuation
import MMSMPhysical.Spine.Flow
import MMSMPhysical.Spine.Quadratic
import MMSMPhysical.Spine.Graph
import MMSMPhysical.Spine.Selection
import MMSMPhysical.Spine.Frontier
import MMSMPhysical.Spine.Emporer

/-!
# MM23, MM28–30. Physical prefix before the all-cell endpoint

For each fixed viscosity, a finite action is a graph hit on the same
integer horizon. A finite Gaussian test bounds the mass of infinite action
on that horizon. These statements do not assume zero defect.
-/

noncomputable section
open MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false

namespace MMSMPhysical

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}

/-- Matching the finite action against the actual residual on one slab. -/
theorem Graphs.prefix_image {F : Flow i ν} (G : Graphs F) (g : Growth F.evolution ν)
    (n : ℕ) :
    finiteRegularity (F.evolution.action ν) n =
      (G.slab n).E ⁻¹' Set.range (G.slab n).residual :=
  (F.evolution.finite_eq (F.continuation g).calibrated n).trans (G.survives_eq n)

/-- Countable intersection of the finite action domains at a fixed viscosity. -/
theorem Graphs.prefix_admission {F : Flow i ν} (G : Graphs F) (g : Growth F.evolution ν) :
    G.model.admitted = ⋂ n, finiteRegularity (F.evolution.action ν) n := by
  rw [G.image, ← F.action_identifies g, regularityDomain_eq_iInter]

/-- An upper bound for missed physical prefixes also controls infinite action.
The event includes a breakdown exactly at the horizon. -/
theorem Screen.prefix_loss {n : ℕ} (S : Screen i ν n) (L : FixedLaw (Data i))
    (F : Flow i ν) (g : Growth F.evolution ν) :
    L.μ {a | F.evolution.action ν n a = ∞} ≤ S.upper L := by
  rw [F.evolution.infinite_eq (F.continuation g).calibrated n]
  exact S.loss_le L F

/-- With the continuation estimates, exhaustive finite tests give zero defect
before a graph family is selected. Exhaustion remains an explicit input. -/
theorem cx_of_exhaustion (L : Laws) (F : Flows) (e : Estimates F) (h : Exhausts L) :
    CX_quantum_exclusion Data (law L) (profile F) :=
  (MMSMQuantumExclusion.cx_iff_windows Data (law L) (profile F)
    (fun i ν => ((F i ν).continuation (e i ν)).calibrated)).mpr
      (windows_of_exhaustion L F h)

end MMSMPhysical
end
