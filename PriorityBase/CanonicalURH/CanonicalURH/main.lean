import CanonicalURH.Spine.Kernel
import CanonicalURH.Spine.Orders
import CanonicalURH.Spine.Sample

/-! Exact family interface. Identification is a named input only
for transfer to an external represented family. -/
set_option autoImplicit false
namespace CanonicalURH
open LanglandsAssembly TheEndOfRH URHCXSpine.Reciprocal

theorem CANONICAL_ARITHMETIC_ADMISSION {J : Type*} (G : J → ℂ → Prop) :
    (BKQRHDualHB.FullURH (admission G) ↔ ∀ j z, G j z → z.re = 1/2) ∧
    (BKQRHDualHB.FullURH (admission G) ↔ UNIVERSAL_RH (imageFamily G)) ∧
    (∀ U : UniversalCompletedLFamily, Identification J G U →
      (BKQRHDualHB.FullURH (admission G) ↔ UNIVERSAL_RH U)) :=
  ⟨full_singletons G, full_image G, fun _ e => full_identified G e⟩

#print axioms CANONICAL_ARITHMETIC_ADMISSION
#print axioms sector_reduction
#print axioms initial_gap
#print axioms kernel_admission
end CanonicalURH
