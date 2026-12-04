/-!
# Native representation trunk and analytical supply contracts

The public mathematical labels remain M1--M6, but the proof dependency used
by the mirror is M4 -> M3 -> M1/M2 -> global compatible representation.
M5/M6 attach as geometry. M7/M8 and the forced branch remain lateral.
-/

import BTierLeanTreeMirror.Core

set_option autoImplicit false

namespace BTierLeanTreeMirror

structure NativeGoals where
  m4AmbientCriticalStokesGraph : Prop
  m3ExactOrdinaryReadout : Prop
  m1m2RegularDomainRepresentation : Prop
  globalCompatibleRepresentation : Prop
  m5LocalFrechetLie : Prop
  m6DensityAndAccessibleFrontier : Prop

/-- The load-bearing native GGH chain, plus its geometric rib. -/
structure NativeSpine (G : NativeGoals) where
  m4 : G.m4AmbientCriticalStokesGraph
  m3 : G.m4AmbientCriticalStokesGraph → G.m3ExactOrdinaryReadout
  m1m2 : G.m3ExactOrdinaryReadout → G.m1m2RegularDomainRepresentation
  globalize : G.m1m2RegularDomainRepresentation → G.globalCompatibleRepresentation
  m5 : G.m1m2RegularDomainRepresentation → G.m5LocalFrechetLie
  m6 : G.m1m2RegularDomainRepresentation →
    G.m5LocalFrechetLie → G.m6DensityAndAccessibleFrontier

theorem NativeSpine.m3Evidence {G : NativeGoals} (S : NativeSpine G) :
    G.m3ExactOrdinaryReadout :=
  S.m3 S.m4

theorem NativeSpine.m1m2Evidence {G : NativeGoals} (S : NativeSpine G) :
    G.m1m2RegularDomainRepresentation :=
  S.m1m2 (S.m3 S.m4)

theorem NativeSpine.globalEvidence {G : NativeGoals} (S : NativeSpine G) :
    G.globalCompatibleRepresentation :=
  S.globalize (S.m1m2 (S.m3 S.m4))

theorem NativeSpine.m5Evidence {G : NativeGoals} (S : NativeSpine G) :
    G.m5LocalFrechetLie :=
  S.m5 (S.m1m2 (S.m3 S.m4))

theorem NativeSpine.m6Evidence {G : NativeGoals} (S : NativeSpine G) :
    G.m6DensityAndAccessibleFrontier := by
  have hrep : G.m1m2RegularDomainRepresentation := S.m1m2 (S.m3 S.m4)
  exact S.m6 hrep (S.m5 hrep)

/-- Checkpoint_Mejor supplies. The fixed-law estimate is deliberately distinct
from the changing-law Measureman statement. -/
structure MejorGoals where
  qfbSamePathTail : Prop
  domainEquivalence : Prop
  weakFouriermanBudget : Prop
  measuremanChangingLaw : Prop
  fixedLawActionEstimate : Prop

/-- The probability input actually consumed by the MMSM action route. -/
structure FixedLawSupply (G : MejorGoals) where
  fixedLaw : G.fixedLawActionEstimate

/-- Deterministic QFB/Fourierman support. This does not imply the fixed-law
probability estimate without an additional argument. -/
structure QFBFouriermanSupply (G : MejorGoals) where
  qfb : G.qfbSamePathTail
  fourierman : G.weakFouriermanBudget

/-- Optional transfer and changing-law results retained in the mirror but not
silently promoted into fixed-law MMSM coverage. -/
structure SupplementalMejorSupply (G : MejorGoals) where
  domainEquivalence : G.domainEquivalence
  changingLawMeasureman : G.measuremanChangingLaw

structure LateralGoals where
  m7UniversalExactAdmission : Prop
  m8AccessibleEndpointWitness : Prop
  duEhDuality : Prop
  m9m10ForcedFrontier : Prop
  m11ThresholdComparison : Prop

/-- The coverage/obstruction fork is recorded beside the MMSM spine, not as a
prerequisite of probability-one admission. -/
structure CoverageObstructionContract (G : LateralGoals) where
  registeredDuality : G.duEhDuality
  constructiveExcludesObstruction :
    G.m7UniversalExactAdmission → ¬ G.m8AccessibleEndpointWitness
  obstructionExcludesConstructive :
    G.m8AccessibleEndpointWitness → ¬ G.m7UniversalExactAdmission

end BTierLeanTreeMirror
