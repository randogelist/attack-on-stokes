import GrandRH.FromUniversal

/-!
# Critical line for a represented Grand zero

The embedding preserves each marked zero. The universal hypothesis is
supplied on the very same family into which the datum is embedded.
-/

set_option autoImplicit false

namespace TheEndOfRH.URHEndpoint.Spine

open LanglandsAssembly

theorem grandCriticalLine {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (E : GrandSubfamilyEmbedding F U) (hURH : UNIVERSAL_RH U)
    (D : F.Datum) (ρ : ℂ) (hz : F.nontrivialZero D ρ) :
    ρ.re = (1 : ℝ) / 2 :=
  UNIVERSAL_TO_GRAND U F E hURH D ρ hz

end TheEndOfRH.URHEndpoint.Spine
