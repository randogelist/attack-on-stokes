import LanglandsAssembly.PoissonLelongTopLevel

/-!
# Strict parameterized Poisson--Lelong consequence interface

All target propositions are supplied by explicit Grand-RH, adapter, and
local-zero-domination arguments.  No selected adapter package or project axiom
is stored in this module.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open PoissonLelongTopLevel

/-- Every explicit global adapter satisfies the PLSI identity. -/
theorem GLOBAL_PLSI_IDENTITY_OF_ADAPTER
    (F : LanglandsFamily)
    (G : GlobalPLSIAdapter F.nontrivialZero) :
    ∀ D, PoissonLelong.PLSI (G.data D) :=
  GLOBAL_PLSI_IDENTITY G

/-- Explicit Grand-RH-plus gives global spectral conservation for an explicit
PLSI adapter. -/
theorem GRAND_RH_PLUS_TO_GLOBAL_PLSI_CONSERVATION
    (F : LanglandsFamily)
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (hGrand : GRAND_RH_PLUS F) :
    GlobalConservation G :=
  (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH F G).2 hGrand

/-- Explicit Grand-RH-plus and explicit local-zero domination give Ramanujan
for the supplied finite-place family. -/
theorem GRAND_RH_PLUS_TO_RAMANUJAN
    (F : LanglandsFamily) {V : Type}
    (S : V → SatakeDatum)
    (B : LocalZeroDomination F S)
    (hGrand : GRAND_RH_PLUS F) :
    RAMANUJAN_GL S :=
  GRAND_RH_TO_RAMANUJAN_OF_LOCAL_ZERO_DOMINATION F S B hGrand

/-- The same explicit inputs give local PLSI conservation for supplied local
adapters. -/
theorem GRAND_RH_PLUS_TO_LOCAL_PLSI_CONSERVATION
    (F : LanglandsFamily) {V : Type}
    (S : V → SatakeDatum)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (B : LocalZeroDomination F S)
    (hGrand : GRAND_RH_PLUS F) :
    LocalConservation L :=
  (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL S L).2
    (GRAND_RH_PLUS_TO_RAMANUJAN F S B hGrand)

/-- Explicit global and local adapters yield the joint conservation endpoint. -/
theorem GRAND_RH_PLUS_TO_GLOBAL_LOCAL_PLSI_CONSERVATION
    (F : LanglandsFamily) {V : Type}
    (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (B : LocalZeroDomination F S)
    (hGrand : GRAND_RH_PLUS F) :
    GLOBAL_LOCAL_PLSI_CONSERVATION G L :=
  ⟨GRAND_RH_PLUS_TO_GLOBAL_PLSI_CONSERVATION F G hGrand,
    GRAND_RH_PLUS_TO_LOCAL_PLSI_CONSERVATION F S L B hGrand⟩

/-- The joint endpoint is exactly the conjunction of explicit Grand RH and
Ramanujan for any supplied adapters. -/
theorem GLOBAL_LOCAL_PLSI_IFF_GRAND_RH_AND_RAMANUJAN
    (F : LanglandsFamily) {V : Type}
    (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v)) :
    GLOBAL_LOCAL_PLSI_CONSERVATION G L ↔
      GRAND_RH_PLUS F ∧ RAMANUJAN_GL S :=
  GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN F S G L

end LanglandsAssembly.NativeImports
