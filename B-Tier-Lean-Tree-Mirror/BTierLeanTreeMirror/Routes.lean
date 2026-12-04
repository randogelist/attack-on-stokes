/-!
# Window and action routes

The two routes are sufficient alternatives. A cell may use a different route
from another dimension, domain or viscosity.
-/

import BTierLeanTreeMirror.Native

set_option autoImplicit false

namespace BTierLeanTreeMirror

structure WindowGoals where
  finiteChartSections : Prop
  horizonRestriction : Prop
  selectedGlobalRealization : Prop
  almostSureRealization : Prop
  finiteChartMass : Prop
  windowAssembly : Prop

/-- The window route accepts either exact selected realization or an
almost-sure realization theorem. -/
structure WindowRoute (G : WindowGoals) where
  finiteSections : G.finiteChartSections
  restriction : G.horizonRestriction
  realization : G.selectedGlobalRealization ∨ G.almostSureRealization
  mass : G.finiteChartMass
  assemble :
    G.finiteChartSections →
    G.horizonRestriction →
    (G.selectedGlobalRealization ∨ G.almostSureRealization) →
    G.finiteChartMass →
    G.windowAssembly

theorem WindowRoute.result {G : WindowGoals} (R : WindowRoute G) :
    G.windowAssembly :=
  R.assemble R.finiteSections R.restriction R.realization R.mass

structure ActionGoals where
  regularDataOnWindow : Prop
  physicalCutoffCriterion : Prop
  globalRegularTraceLift : Prop
  physicalAssembly : Prop

/-- The action route consumes a fixed-law probability estimate from Mejor,
not the varying-law Measureman statement. -/
structure ActionRoute (M : MejorGoals) (G : ActionGoals) where
  fixedLawSupply : FixedLawSupply M
  physicalCriterion : G.physicalCutoffCriterion
  globalLift : G.globalRegularTraceLift
  regularWindowToLift : G.regularDataOnWindow → G.globalRegularTraceLift
  assemble :
    G.physicalCutoffCriterion →
    M.fixedLawActionEstimate →
    G.globalRegularTraceLift →
    G.physicalAssembly

theorem ActionRoute.result {M : MejorGoals} {G : ActionGoals}
    (R : ActionRoute M G) : G.physicalAssembly :=
  R.assemble R.physicalCriterion R.fixedLawSupply.fixedLaw R.globalLift

end BTierLeanTreeMirror
