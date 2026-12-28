import CanonicalURH.M149Transfer.Spine.Native
import CanonicalURH.M149Transfer.Spine.Majority
import CanonicalURH.M149Transfer.Spine.Checks
import CanonicalURH.M149Transfer.Spine.Checks176
import CanonicalURH.M149Transfer.Spine.ArithmeticTransfer

/-! Native receiver. The separate join module attaches the literal machine.
Every analytic and registry dependency is an explicit argument. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer
variable {D I : Type*} {R : URH.Registry D} {A : Tests D I}

theorem native_of_projected (hr : CX_RH) (hm : DirichletLine)
    (ht : (ofRegistry R).Projected) : URH.Canonical R :=
  (native_iff R).mp (Germs.of_projected hr hm ht)

theorem native_of_87 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R)) (hr : CX_RH) (hm : DirichletLine)
    (ht : A.Rate87) : URH.Canonical R :=
  (native_iff R).mp (Tests.canonical_of_rate red an hr hm ht)

theorem native_of_83 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R)) (hr : CX_RH) (hm : DirichletLine)
    (ht : A.CX_M149_TRANSFER) : URH.Canonical R :=
  (native_iff R).mp (Tests.canonical_of_budget red an hr hm ht)

theorem native_iff_83 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R)) (recov : A.Recovery (ofRegistry R))
    (hr : CX_RH) (hm : DirichletLine) :
    URH.Canonical R ↔ A.CX_M149_TRANSFER :=
  ⟨fun h => Tests.budget_of_canonical recov ((native_iff R).mpr h),
    native_of_83 red an hr hm⟩

end UniversalRHTransfer
end

/-! The native entry points for the revised arithmetic condition. -/
noncomputable section
namespace UniversalRHTransfer
variable {D I Row : Type*} {R : URH.Registry D} {A : Tests D I}

theorem native_of_176 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis176 (ofRegistry R)) (hr : CX_RH) (hm : DirichletLine)
    (ht : A.Transfer176) : URH.Canonical R :=
  (native_iff R).mp (Tests.canonical_of_176 red an hr hm ht)

theorem native_iff_176 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis176 (ofRegistry R)) (recov : A.ClearingRecovery176 (ofRegistry R))
    (hr : CX_RH) (hm : DirichletLine) : URH.Canonical R ↔ A.Transfer176 :=
  (native_iff R).symm.trans (Tests.canonical_iff_176 red an recov hr hm)

theorem native_of_181 {data : Cuspidal181.Data Row} {d4 : I → Prop} {cusp : Row → D}
    (red : A.RegistryReduction (ofRegistry R)) (an : A.Analysis176 (ofRegistry R))
    (sec : A.Sectors181 (ofRegistry R) data d4 cusp)
    (hr : CX_RH) (hm : DirichletLine) (ht : A.Split181 data d4) : URH.Canonical R :=
  (native_iff R).mp (Tests.canonical_of_181 red an sec hr hm ht)

end UniversalRHTransfer
end

/-! The r3 forward receiver uses the exact rational certificate predicate. -/
noncomputable section
namespace UniversalRHTransfer
variable {D I Row : Type*} {R : URH.Registry D} {T : TaylorRows D I}

theorem native_of_rational176 (red : T.toTests.RegistryReduction (ofRegistry R))
    (an : T.toTests.Analysis176 (ofRegistry R))
    (hr : CX_RH) (hm : DirichletLine) (ht : R3.CX_M149_TRANSFER T) :
    URH.Canonical R :=
  (native_iff R).mp (T.canonical_of_rational red an hr hm ht)

theorem native_of_arithmetic181 {data : Cuspidal181.Data Row} {d4 : I → Prop} {cusp : Row → D}
    (red : T.toTests.RegistryReduction (ofRegistry R)) (an : T.toTests.Analysis176 (ofRegistry R))
    (sec : T.toTests.Sectors181 (ofRegistry R) data d4 cusp)
    (hr : CX_RH) (hm : DirichletLine) (ht : T.ArithmeticSplit data d4) :
    URH.Canonical R :=
  (native_iff R).mp (T.canonical_of_arithmeticSplit red an sec hr hm ht)

end UniversalRHTransfer
end
