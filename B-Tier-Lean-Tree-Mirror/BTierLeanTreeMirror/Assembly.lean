/-!
# Per-cell and all-dimensional MMSM assembly

This module is the capstone of the mirror. It proves only the logical assembly:
when every indexed cell supplies the common native trunk and one discharged
route, the corresponding soundness-and-full-mass claims hold for every cell.
-/

import BTierLeanTreeMirror.Routes

set_option autoImplicit false

namespace BTierLeanTreeMirror

structure CellGoals where
  common : CommonGoals
  native : NativeGoals
  mejor : MejorGoals
  window : WindowGoals
  action : ActionGoals
  claim : FrontierClaim

/-- The selected proof route for one dimension/domain/viscosity. -/
inductive RouteEvidence (M : MejorGoals) (W : WindowGoals) (A : ActionGoals) where
  | window (route : WindowRoute W)
  | action (route : ActionRoute M A)

/-- A complete B-Tier cell. M5/M6 remain available through `native`, but the
frontier closure uses only the native representation/globalization trunk. -/
structure CellAssembly (G : CellGoals) where
  common : CommonEvidence G.common
  native : NativeSpine G.native
  frontierOfWindow :
    G.native.globalCompatibleRepresentation →
    G.common.fixedLaw →
    G.common.completedMeasurability →
    G.common.selectedReadoutSound →
    G.window.windowAssembly →
    G.claim.Holds
  frontierOfAction :
    G.native.globalCompatibleRepresentation →
    G.common.fixedLaw →
    G.common.completedMeasurability →
    G.common.selectedReadoutSound →
    G.action.physicalAssembly →
    G.claim.Holds
  route : RouteEvidence G.mejor G.window G.action

theorem CellAssembly.closes {G : CellGoals} (S : CellAssembly G) :
    G.claim.Holds := by
  have hglobal : G.native.globalCompatibleRepresentation :=
    NativeSpine.globalEvidence S.native
  cases S.route with
  | window route =>
      exact S.frontierOfWindow hglobal S.common.fixedLaw
        S.common.completedMeasurability S.common.selectedReadoutSound
        (WindowRoute.result route)
  | action route =>
      exact S.frontierOfAction hglobal S.common.fixedLaw
        S.common.completedMeasurability S.common.selectedReadoutSound
        (ActionRoute.result route)

/-- The family of goals indexed by every dimension/domain/positive viscosity. -/
structure GoalFamily (P : ParameterSystem) where
  cell : Case → PositiveViscosity P → CellGoals

/-- The final MMSM proposition represented by this mirror. -/
def MMSMAllDimensions (P : ParameterSystem) (F : GoalFamily P) : Prop :=
  ∀ (i : Case) (ν : PositiveViscosity P), (F.cell i ν).claim.Holds

/-- One complete cell assembly for every quantified triple. -/
structure AllDimensionsAssembly (P : ParameterSystem) (F : GoalFamily P) where
  cellAssembly : ∀ (i : Case) (ν : PositiveViscosity P), CellAssembly (F.cell i ν)

/-- Logical closure of the final B-Tier Lean tree. This theorem does not supply
any native analytic premise; applications must construct every cell. -/
theorem AllDimensionsAssembly.closes {P : ParameterSystem} {F : GoalFamily P}
    (S : AllDimensionsAssembly P F) : MMSMAllDimensions P F :=
  fun i ν => CellAssembly.closes (S.cellAssembly i ν)

end BTierLeanTreeMirror
