import BTierLeanTreeMirror.MMSM.Core

/-!
# Native MMSM spine

The public labels remain M1--M6.  Their load-bearing proof order is
M4 -> M3 -> M1/M2 -> compatible global representation.  M5/M6 attach as
geometry and do not by themselves prove probability-one coverage.
-/

set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

/-- The native representation contract for one selected global model. -/
structure NativeSpine {D : Type u} (M : Model.{u,v} D) : Prop where
  ambientCriticalStokes : Prop
  exactOrdinaryReadout : Prop
  regularDomainRepresentation : Prop
  compatibleGlobalRepresentation : Prop
  geometricStructure : Prop

  ambient : ambientCriticalStokes
  readout : ambientCriticalStokes → exactOrdinaryReadout
  sound : exactOrdinaryReadout → M.admitted ⊆ M.regular
  represent : exactOrdinaryReadout → regularDomainRepresentation
  globalize : regularDomainRepresentation → compatibleGlobalRepresentation
  geometrize : regularDomainRepresentation → geometricStructure

theorem NativeSpine.soundness {D : Type u} {M : Model.{u,v} D}
    (S : NativeSpine M) : M.admitted ⊆ M.regular :=
  S.sound (S.readout S.ambient)

theorem NativeSpine.globalEvidence {D : Type u} {M : Model.{u,v} D}
    (S : NativeSpine M) : S.compatibleGlobalRepresentation :=
  S.globalize (S.represent (S.readout S.ambient))

theorem NativeSpine.geometryEvidence {D : Type u} {M : Model.{u,v} D}
    (S : NativeSpine M) : S.geometricStructure :=
  S.geometrize (S.represent (S.readout S.ambient))

end BTierLeanTreeMirror.MMSM
