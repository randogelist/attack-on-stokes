import LanglandsAssembly.ATierableAxiomEndpoints
import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.UniversalGrandRHBridge
import AttackOnTPC.ArithmeticCore
import GoldbachConjecture.FiniteCore
import MasterPackage.Challengers
import MasterPackage.ArithmeticSpecialisations
import MasterPackage.SpectralSpecialisations

set_option autoImplicit false
noncomputable section

namespace MasterPackage

/-!
# MASTER_PACKAGE — first theorem package

This is the first source-level package for the master identity architecture.

The package has three layers:

1. five equivalent master formulations: AHVR, GP, HVR, BKQR, Herglotz;
2. internal sector specialisations;
3. external challengers.

Accepted project inputs are exposed only through `AX_*` fields copied from
`LanglandsAssembly.ATierableAxiomEndpoints`. The master correlation completion,
sector maps, and challenger bridges remain explicit `WX_*` hypotheses.

No new axiom is declared here. In particular, Universal RH, the sharp AHVRPNT
statement, Dickson, Hardy--Littlewood, Twin Primes, and Strong Goldbach remain
targets rather than admitted inputs.
-/

open LanglandsAssembly

/-- Accepted A-Tierable project inputs, renamed into the `AX_*` layer. -/
structure AXInputs where
  AX_QQRH :
    ATierableAxiomEndpoints.QQRHEndpoint
  AX_HVR_BERNSTEIN :
    ATierableAxiomEndpoints.HVRBernsteinEndpoint
  AX_HVR_RESOLVENT :
    ATierableAxiomEndpoints.HVRResolventEndpoint
  AX_PRINCIPAL_AHVR :
    ATierableAxiomEndpoints.PrincipalAHVREndpoint
  AX_PRINCIPAL_AHVRPNT :
    ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint
  AX_HXY :
    ATierableAxiomEndpoints.HXYEndpointPackage
  AX_CAYLEY_CLOSURE :
    ATierableAxiomEndpoints.CayleyClosureEndpointPackage
  AX_CAYLEY_STRUCTURAL :
    ATierableAxiomEndpoints.CayleyStructuralEndpointPackage
  AX_DIRICHLET_GRH_IDENTITIES :
    ATierableAxiomEndpoints.DirichletGRHIdentityEndpoint
  AX_DEDEKIND_RH :
    ATierableAxiomEndpoints.DedekindRHAxiomEndpointPackage

namespace AXInputs

/-- Convert the existing project registry into the explicit master-package AX layer. -/
def ofBatch
    (B : ATierableAxiomEndpoints.AxiomEndpointBatch) : AXInputs where
  AX_QQRH := B.qqrh
  AX_HVR_BERNSTEIN := B.hvrBernstein
  AX_HVR_RESOLVENT := B.hvrResolvent
  AX_PRINCIPAL_AHVR := B.principalAHVR
  AX_PRINCIPAL_AHVRPNT := B.principalAHVRPNT
  AX_HXY := B.hxy
  AX_CAYLEY_CLOSURE := B.cayleyClosure
  AX_CAYLEY_STRUCTURAL := B.cayleyStructural
  AX_DIRICHLET_GRH_IDENTITIES := B.dirichletGRH
  AX_DEDEKIND_RH := B.dedekindRH

end AXInputs

/-- Exact registered AX input bundle. This introduces no new axiom. -/
def REGISTERED_AX_INPUTS : AXInputs :=
  AXInputs.ofBatch ATierableAxiomEndpoints.endpointBatch

/-- The project already supplies an inhabitant of the registered AX layer. -/
theorem REGISTERED_AX_INPUTS_AVAILABLE : Nonempty AXInputs :=
  ⟨REGISTERED_AX_INPUTS⟩

/-!
## Concrete AHVR master formulation

This is the single conjectural AHVR face used by the canonical front door.
The registered AX bundle is a parameter, not a conclusion.  The new content is
the correlation completion into concrete spectral and arithmetic sectors.
-/

/-- Full AHVR correlation-completion formulation over one AX background. -/
structure AHVRMasterFormulation
    (U : UniversalCompletedLFamily) (AX : AXInputs) : Prop where
  zeroLine :
    SpectralSpecialisations.ZeroLineSector AX.AX_CAYLEY_STRUCTURAL.endpoint U
  onePoint :
    SpectralSpecialisations.OnePointSector
  affineHardyLittlewood :
    ArithmeticSpecialisations.AffineSector
  affineTailPrimeCount :
    ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector
  twinGPTail :
    ArithmeticSpecialisations.TwinGPTailSector
  goldbachAllRangeWeightedPositive :
    ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector

/-- The five equal-status formulations of the one master identity. -/
structure Formulations where
  ahvr : Prop
  gp : Prop
  hvr : Prop
  bkqr : Prop
  herglotz : Prop

abbrev MASTER_FORMULATION_AHVR (F : Formulations) : Prop := F.ahvr
abbrev MASTER_FORMULATION_GP (F : Formulations) : Prop := F.gp
abbrev MASTER_FORMULATION_HVR (F : Formulations) : Prop := F.hvr
abbrev MASTER_FORMULATION_BKQR (F : Formulations) : Prop := F.bkqr
abbrev MASTER_FORMULATION_HERGLOTZ (F : Formulations) : Prop := F.herglotz

/-- Equivalence atlas asserting that all five formulations encode one identity. -/
structure MasterEquivalenceAtlas (F : Formulations) : Prop where
  ahvr_iff_gp : F.ahvr ↔ F.gp
  gp_iff_hvr : F.gp ↔ F.hvr
  hvr_iff_bkqr : F.hvr ↔ F.bkqr
  bkqr_iff_herglotz : F.bkqr ↔ F.herglotz

/-- The master package is the simultaneous realization of all five formulations. -/
def MASTER_PACKAGE (F : Formulations) : Prop :=
  F.ahvr ∧ F.gp ∧ F.hvr ∧ F.bkqr ∧ F.herglotz

/-- Any one AHVR realization generates the full five-formulation package. -/
theorem MASTER_PACKAGE_OF_AHVR
    (F : Formulations) (A : MasterEquivalenceAtlas F)
    (h : F.ahvr) :
    MASTER_PACKAGE F := by
  have hgp : F.gp := A.ahvr_iff_gp.mp h
  have hhvr : F.hvr := A.gp_iff_hvr.mp hgp
  have hbkqr : F.bkqr := A.hvr_iff_bkqr.mp hhvr
  have hherglotz : F.herglotz := A.bkqr_iff_herglotz.mp hbkqr
  exact ⟨h, ⟨hgp, ⟨hhvr, ⟨hbkqr, hherglotz⟩⟩⟩⟩

theorem MASTER_PACKAGE_IFF_AHVR
    (F : Formulations) (A : MasterEquivalenceAtlas F) :
    MASTER_PACKAGE F ↔ F.ahvr := by
  constructor
  · intro h
    exact h.1
  · exact MASTER_PACKAGE_OF_AHVR F A

theorem MASTER_PACKAGE_IFF_GP
    (F : Formulations) (A : MasterEquivalenceAtlas F) :
    MASTER_PACKAGE F ↔ F.gp := by
  constructor
  · intro h
    exact h.2.1
  · intro h
    exact MASTER_PACKAGE_OF_AHVR F A (A.ahvr_iff_gp.mpr h)

theorem MASTER_PACKAGE_IFF_HVR
    (F : Formulations) (A : MasterEquivalenceAtlas F) :
    MASTER_PACKAGE F ↔ F.hvr := by
  constructor
  · intro h
    exact h.2.2.1
  · intro h
    have hgp : F.gp := A.gp_iff_hvr.mpr h
    exact MASTER_PACKAGE_OF_AHVR F A (A.ahvr_iff_gp.mpr hgp)

theorem MASTER_PACKAGE_IFF_BKQR
    (F : Formulations) (A : MasterEquivalenceAtlas F) :
    MASTER_PACKAGE F ↔ F.bkqr := by
  constructor
  · intro h
    exact h.2.2.2.1
  · intro h
    have hhvr : F.hvr := A.hvr_iff_bkqr.mpr h
    have hgp : F.gp := A.gp_iff_hvr.mpr hhvr
    exact MASTER_PACKAGE_OF_AHVR F A (A.ahvr_iff_gp.mpr hgp)

theorem MASTER_PACKAGE_IFF_HERGLOTZ
    (F : Formulations) (A : MasterEquivalenceAtlas F) :
    MASTER_PACKAGE F ↔ F.herglotz := by
  constructor
  · intro h
    exact h.2.2.2.2
  · intro h
    have hbkqr : F.bkqr := A.bkqr_iff_herglotz.mpr h
    have hhvr : F.hvr := A.hvr_iff_bkqr.mpr hbkqr
    have hgp : F.gp := A.gp_iff_hvr.mpr hhvr
    exact MASTER_PACKAGE_OF_AHVR F A (A.ahvr_iff_gp.mpr hgp)

/-- Internal sectors obtained by restricting the master identity. -/
structure Specialisations where
  zeroLine : Prop
  onePoint : Prop
  affineDihedral : Prop
  affine : Prop
  fixedShift : Prop
  primePairs : Prop
  twinPair : Prop
  reflection : Prop
  goldbachReflection : Prop

abbrev SPECIALISATION_ZERO_LINE (S : Specialisations) : Prop := S.zeroLine
abbrev SPECIALISATION_ONE_POINT (S : Specialisations) : Prop := S.onePoint
abbrev SPECIALISATION_AFFINE_DIHEDRAL (S : Specialisations) : Prop := S.affineDihedral
abbrev SPECIALISATION_AFFINE (S : Specialisations) : Prop := S.affine
abbrev SPECIALISATION_FIXED_SHIFT (S : Specialisations) : Prop := S.fixedShift
abbrev SPECIALISATION_PRIME_PAIRS (S : Specialisations) : Prop := S.primePairs
abbrev SPECIALISATION_TWIN_PAIR (S : Specialisations) : Prop := S.twinPair
abbrev SPECIALISATION_REFLECTION (S : Specialisations) : Prop := S.reflection
abbrev SPECIALISATION_GOLDBACH_REFLECTION (S : Specialisations) : Prop :=
  S.goldbachReflection

/--
Work-required sector maps. These are explicit hypotheses, not accepted AX
inputs and not consequences of compilation.
-/
structure SpecialisationWorkInputs
    (F : Formulations) (S : Specialisations) : Prop where
  WX_MASTER_TO_ZERO_LINE :
    F.ahvr → S.zeroLine
  WX_MASTER_TO_ONE_POINT :
    F.ahvr → S.onePoint
  WX_MASTER_TO_AFFINE_DIHEDRAL :
    F.ahvr → S.affineDihedral
  WX_AFFINE_DIHEDRAL_TO_AFFINE :
    S.affineDihedral → S.affine
  WX_AFFINE_DIHEDRAL_TO_REFLECTION :
    S.affineDihedral → S.reflection
  WX_AFFINE_TO_FIXED_SHIFT :
    S.affine → S.fixedShift
  WX_FIXED_SHIFT_TO_PRIME_PAIRS :
    S.fixedShift → S.primePairs
  WX_PRIME_PAIRS_TO_TWIN_PAIR :
    S.primePairs → S.twinPair
  WX_REFLECTION_TO_GOLDBACH_REFLECTION :
    S.reflection → S.goldbachReflection

/-!
The challenger layer reuses literal project predicates for Universal RH,
sharp AHVRPNT, TPC, and Strong Goldbach, and literal arithmetic definitions
from `MasterPackage.ChallengerDefinitions` for Dickson and Hardy--Littlewood.
-/

abbrev CHALLENGER_UNIVERSAL_RH
    (U : UniversalCompletedLFamily) : Prop :=
  UNIVERSAL_RH_PLUS U

abbrev CHALLENGER_AHVRPNT : Prop :=
  AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL

abbrev CHALLENGER_DICKSON : Prop :=
  ChallengerDefinitions.FiniteAffineSystem.DicksonConjecture

abbrev CHALLENGER_HARDY_LITTLEWOOD : Prop :=
  ChallengerDefinitions.ShiftPattern.HardyLittlewoodFixedShiftConjecture

abbrev CHALLENGER_TWIN_PRIME : Prop :=
  AttackOnTPC.TwinPrimeConjecture

abbrev CHALLENGER_STRONG_GOLDBACH : Prop :=
  GoldbachConjecture.FiniteCore.StrongGoldbach

/-- The externally named challenge bundle. -/
def CHALLENGERS
    (U : UniversalCompletedLFamily) : Prop :=
  CHALLENGER_UNIVERSAL_RH U ∧
  CHALLENGER_AHVRPNT ∧
  CHALLENGER_DICKSON ∧
  CHALLENGER_HARDY_LITTLEWOOD ∧
  CHALLENGER_TWIN_PRIME ∧
  CHALLENGER_STRONG_GOLDBACH

/-- Every named Challenger follows theoremically from the concrete AHVR face. -/
theorem AHVR_MASTER_FORMULATION_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily) (AX : AXInputs)
    (h : AHVRMasterFormulation U AX) :
    CHALLENGERS U := by
  have hUniversalRH : CHALLENGER_UNIVERSAL_RH U :=
    SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH
      AX.AX_CAYLEY_STRUCTURAL.endpoint U h.zeroLine
  have hAHVRPNT : CHALLENGER_AHVRPNT :=
    SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT h.onePoint
  have hDickson : CHALLENGER_DICKSON :=
    ArithmeticSpecialisations.AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
      h.affineTailPrimeCount
  have hHardyLittlewood : CHALLENGER_HARDY_LITTLEWOOD :=
    ArithmeticSpecialisations.AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT
      h.affineHardyLittlewood
  have hTPC : CHALLENGER_TWIN_PRIME :=
    ArithmeticSpecialisations.TWIN_GP_TAIL_TO_TPC h.twinGPTail
  have hGoldbach : CHALLENGER_STRONG_GOLDBACH :=
    ArithmeticSpecialisations.GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      h.goldbachAllRangeWeightedPositive
  exact
    ⟨hUniversalRH, hAHVRPNT, hDickson, hHardyLittlewood, hTPC, hGoldbach⟩


/-- Explicit unresolved bridges from internal sectors to named challengers. -/
structure ChallengerWorkInputs
    (U : UniversalCompletedLFamily)
    (S : Specialisations) : Prop where
  WX_ZERO_LINE_TO_UNIVERSAL_RH :
    S.zeroLine → CHALLENGER_UNIVERSAL_RH U
  WX_ONE_POINT_TO_AHVRPNT :
    S.onePoint → CHALLENGER_AHVRPNT
  WX_AFFINE_TO_DICKSON :
    S.affine → CHALLENGER_DICKSON
  WX_FIXED_SHIFT_TO_HARDY_LITTLEWOOD :
    S.fixedShift → CHALLENGER_HARDY_LITTLEWOOD
  WX_TWIN_PAIR_TO_TPC :
    S.twinPair → CHALLENGER_TWIN_PRIME
  WX_GOLDBACH_REFLECTION_TO_STRONG_GOLDBACH :
    S.goldbachReflection → CHALLENGER_STRONG_GOLDBACH

/--
The central work input: the accepted A-Tierable AX registry must be upgraded to
the full AHVR master correlation formulation. This is deliberately `WX_*`.
-/
structure MasterCorrelationWorkInput
    (F : Formulations) : Prop where
  WX_AX_TO_MASTER_AHVR :
    AXInputs → F.ahvr

/--
First theorem package.

Given the accepted AX input bundle and the three explicit work layers
(correlation completion, sector maps, challenger bridges), the five-formulation
master identity holds and all six challengers follow.
-/
theorem MASTER_PACKAGE_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (F : Formulations) (S : Specialisations)
    (A : MasterEquivalenceAtlas F)
    (Wmaster : MasterCorrelationWorkInput F)
    (Wspec : SpecialisationWorkInputs F S)
    (Wchallenger : ChallengerWorkInputs U S)
    (AX : AXInputs) :
    MASTER_PACKAGE F ∧ CHALLENGERS U := by
  have hahvr : F.ahvr := Wmaster.WX_AX_TO_MASTER_AHVR AX
  have hmaster : MASTER_PACKAGE F :=
    MASTER_PACKAGE_OF_AHVR F A hahvr

  have hzero : S.zeroLine :=
    Wspec.WX_MASTER_TO_ZERO_LINE hahvr
  have hone : S.onePoint :=
    Wspec.WX_MASTER_TO_ONE_POINT hahvr
  have hadihedral : S.affineDihedral :=
    Wspec.WX_MASTER_TO_AFFINE_DIHEDRAL hahvr
  have haffine : S.affine :=
    Wspec.WX_AFFINE_DIHEDRAL_TO_AFFINE hadihedral
  have hreflection : S.reflection :=
    Wspec.WX_AFFINE_DIHEDRAL_TO_REFLECTION hadihedral
  have hfixed : S.fixedShift :=
    Wspec.WX_AFFINE_TO_FIXED_SHIFT haffine
  have hpairs : S.primePairs :=
    Wspec.WX_FIXED_SHIFT_TO_PRIME_PAIRS hfixed
  have htwin : S.twinPair :=
    Wspec.WX_PRIME_PAIRS_TO_TWIN_PAIR hpairs
  have hgoldbachReflection : S.goldbachReflection :=
    Wspec.WX_REFLECTION_TO_GOLDBACH_REFLECTION hreflection

  have hUniversalRH : CHALLENGER_UNIVERSAL_RH U :=
    Wchallenger.WX_ZERO_LINE_TO_UNIVERSAL_RH hzero
  have hAHVRPNT : CHALLENGER_AHVRPNT :=
    Wchallenger.WX_ONE_POINT_TO_AHVRPNT hone
  have hDickson : CHALLENGER_DICKSON :=
    Wchallenger.WX_AFFINE_TO_DICKSON haffine
  have hHardyLittlewood : CHALLENGER_HARDY_LITTLEWOOD :=
    Wchallenger.WX_FIXED_SHIFT_TO_HARDY_LITTLEWOOD hfixed
  have hTPC : CHALLENGER_TWIN_PRIME :=
    Wchallenger.WX_TWIN_PAIR_TO_TPC htwin
  have hGoldbach : CHALLENGER_STRONG_GOLDBACH :=
    Wchallenger.WX_GOLDBACH_REFLECTION_TO_STRONG_GOLDBACH hgoldbachReflection

  exact
    ⟨hmaster,
      ⟨hUniversalRH,
        ⟨hAHVRPNT,
          ⟨hDickson,
            ⟨hHardyLittlewood,
              ⟨hTPC, hGoldbach⟩⟩⟩⟩⟩⟩

/--
Canonical front door using the project's registered A-Tierable AX endpoints.
No target challenger is inserted into the AX bundle.
-/
theorem REGISTERED_AX_MASTER_PACKAGE_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (F : Formulations) (S : Specialisations)
    (A : MasterEquivalenceAtlas F)
    (Wmaster : MasterCorrelationWorkInput F)
    (Wspec : SpecialisationWorkInputs F S)
    (Wchallenger : ChallengerWorkInputs U S) :
    MASTER_PACKAGE F ∧ CHALLENGERS U :=
  MASTER_PACKAGE_DEFEATS_CHALLENGERS
    U F S A Wmaster Wspec Wchallenger REGISTERED_AX_INPUTS

/-!
## Reduced literal-arithmetic capstone

The generic first theorem above intentionally permits arbitrary specialisation
slots.  The reduced capstone below uses the literal arithmetic sectors from
`MasterPackage.ArithmeticSpecialisations`.  Three former sector bridges are
now theorems:

* affine Hardy--Littlewood -> fixed-shift Hardy--Littlewood;
* fixed shifts -> all fixed even prime-pair laws -> twin-pair law;
* Goldbach reflection margin -> eventual Strong Goldbach.

Only the remaining genuinely open bridges stay `WX_*`.
-/

structure ReducedSpecialisationWorkInputs
    (F : Formulations) (S : Specialisations) : Prop where
  WX_MASTER_TO_ZERO_LINE :
    F.ahvr → S.zeroLine
  WX_MASTER_TO_ONE_POINT :
    F.ahvr → S.onePoint
  WX_MASTER_TO_AFFINE_HARDY_LITTLEWOOD :
    F.ahvr → ArithmeticSpecialisations.AffineSector
  WX_MASTER_TO_GOLDBACH_REFLECTION :
    F.ahvr → ArithmeticSpecialisations.GoldbachReflectionSector

structure ReducedChallengerWorkInputs
    (U : UniversalCompletedLFamily) (S : Specialisations) : Prop where
  WX_ZERO_LINE_TO_UNIVERSAL_RH :
    S.zeroLine → CHALLENGER_UNIVERSAL_RH U
  WX_ONE_POINT_TO_AHVRPNT :
    S.onePoint → CHALLENGER_AHVRPNT
  WX_AFFINE_HARDY_LITTLEWOOD_TO_DICKSON :
    ArithmeticSpecialisations.AffineSector → CHALLENGER_DICKSON
  WX_TWIN_WEIGHTED_TO_TPC :
    ArithmeticSpecialisations.TwinPairSector → CHALLENGER_TWIN_PRIME
  WX_EVENTUAL_TO_STRONG_GOLDBACH :
    GoldbachConjecture.QuarterScaleArithmetic.EventualStrongGoldbach →
      CHALLENGER_STRONG_GOLDBACH

/--
Reduced front door using the registered AX layer and literal arithmetic
specialisations.  Hardy--Littlewood and the intermediate pair/reflection
reductions no longer occur as work axioms.
-/
theorem REGISTERED_AX_REDUCED_MASTER_PACKAGE_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (F : Formulations) (S : Specialisations)
    (A : MasterEquivalenceAtlas F)
    (Wmaster : MasterCorrelationWorkInput F)
    (Wspec : ReducedSpecialisationWorkInputs F S)
    (Wchallenger : ReducedChallengerWorkInputs U S) :
    MASTER_PACKAGE F ∧ CHALLENGERS U := by
  have hahvr : F.ahvr :=
    Wmaster.WX_AX_TO_MASTER_AHVR REGISTERED_AX_INPUTS
  have hmaster : MASTER_PACKAGE F :=
    MASTER_PACKAGE_OF_AHVR F A hahvr

  have hzero : S.zeroLine :=
    Wspec.WX_MASTER_TO_ZERO_LINE hahvr
  have hone : S.onePoint :=
    Wspec.WX_MASTER_TO_ONE_POINT hahvr

  have haffine : ArithmeticSpecialisations.AffineSector :=
    Wspec.WX_MASTER_TO_AFFINE_HARDY_LITTLEWOOD hahvr
  have hfixed : ArithmeticSpecialisations.FixedShiftSector :=
    ArithmeticSpecialisations.AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT haffine
  have hpairs : ArithmeticSpecialisations.PrimePairSector :=
    ArithmeticSpecialisations.FIXED_SHIFT_TO_PRIME_PAIR_SECTOR hfixed
  have htwin : ArithmeticSpecialisations.TwinPairSector :=
    ArithmeticSpecialisations.PRIME_PAIR_SECTOR_TO_TWIN_PAIR hpairs

  have hreflection : ArithmeticSpecialisations.GoldbachReflectionSector :=
    Wspec.WX_MASTER_TO_GOLDBACH_REFLECTION hahvr
  have heventual :
      GoldbachConjecture.QuarterScaleArithmetic.EventualStrongGoldbach :=
    ArithmeticSpecialisations.GOLDBACH_REFLECTION_TO_EVENTUAL_STRONG_GOLDBACH
      hreflection

  have hUniversalRH : CHALLENGER_UNIVERSAL_RH U :=
    Wchallenger.WX_ZERO_LINE_TO_UNIVERSAL_RH hzero
  have hAHVRPNT : CHALLENGER_AHVRPNT :=
    Wchallenger.WX_ONE_POINT_TO_AHVRPNT hone
  have hDickson : CHALLENGER_DICKSON :=
    Wchallenger.WX_AFFINE_HARDY_LITTLEWOOD_TO_DICKSON haffine
  have hHardyLittlewood : CHALLENGER_HARDY_LITTLEWOOD :=
    hfixed
  have hTPC : CHALLENGER_TWIN_PRIME :=
    Wchallenger.WX_TWIN_WEIGHTED_TO_TPC htwin
  have hGoldbach : CHALLENGER_STRONG_GOLDBACH :=
    Wchallenger.WX_EVENTUAL_TO_STRONG_GOLDBACH heventual

  exact
    ⟨hmaster,
      ⟨hUniversalRH,
        ⟨hAHVRPNT,
          ⟨hDickson,
            ⟨hHardyLittlewood,
              ⟨hTPC, hGoldbach⟩⟩⟩⟩⟩⟩

#print axioms MasterPackage.REGISTERED_AX_REDUCED_MASTER_PACKAGE_DEFEATS_CHALLENGERS

/-!
## Challenger-theorem capstone

This layer moves all arithmetic challenger exits out of the WX layer.
The remaining work inputs only identify the master AHVR formulation with
concrete specialisation sectors and identify its zero-line/one-point shadows.
Dickson, Hardy--Littlewood, TPC, and Strong Goldbach then follow by theorems.
-/

structure ChallengerSectorWorkInputs
    (F : Formulations) (S : Specialisations) : Prop where
  WX_MASTER_TO_ZERO_LINE :
    F.ahvr → S.zeroLine
  WX_MASTER_TO_ONE_POINT :
    F.ahvr → S.onePoint
  WX_MASTER_TO_AFFINE_HARDY_LITTLEWOOD :
    F.ahvr → ArithmeticSpecialisations.AffineSector
  WX_MASTER_TO_AFFINE_TAIL_PRIME_COUNT :
    F.ahvr → ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector
  WX_MASTER_TO_TWIN_GP_TAIL :
    F.ahvr → ArithmeticSpecialisations.TwinGPTailSector
  WX_MASTER_TO_GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE :
    F.ahvr → ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector

/--
Only the spectral identification of the zero-line and one-point shadows remains
between specialisations and their named challengers in this capstone.
-/
structure SpectralChallengerWorkInputs
    (U : UniversalCompletedLFamily) (S : Specialisations) : Prop where
  WX_ZERO_LINE_TO_UNIVERSAL_RH :
    S.zeroLine → CHALLENGER_UNIVERSAL_RH U
  WX_ONE_POINT_TO_AHVRPNT :
    S.onePoint → CHALLENGER_AHVRPNT

/--
First challenger-theorem package: all four arithmetic challengers are now
theoremic consequences of concrete sectors.  No challenger proposition is
accepted as an AX input.
-/
theorem REGISTERED_AX_CHALLENGER_THEOREM_PACKAGE
    (U : UniversalCompletedLFamily)
    (F : Formulations) (S : Specialisations)
    (A : MasterEquivalenceAtlas F)
    (Wmaster : MasterCorrelationWorkInput F)
    (Wsector : ChallengerSectorWorkInputs F S)
    (Wspectral : SpectralChallengerWorkInputs U S) :
    MASTER_PACKAGE F ∧ CHALLENGERS U := by
  have hahvr : F.ahvr :=
    Wmaster.WX_AX_TO_MASTER_AHVR REGISTERED_AX_INPUTS
  have hmaster : MASTER_PACKAGE F :=
    MASTER_PACKAGE_OF_AHVR F A hahvr

  have hzero : S.zeroLine :=
    Wsector.WX_MASTER_TO_ZERO_LINE hahvr
  have hone : S.onePoint :=
    Wsector.WX_MASTER_TO_ONE_POINT hahvr

  have haffineHL : ArithmeticSpecialisations.AffineSector :=
    Wsector.WX_MASTER_TO_AFFINE_HARDY_LITTLEWOOD hahvr
  have hfixed : ArithmeticSpecialisations.FixedShiftSector :=
    ArithmeticSpecialisations.AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT haffineHL

  have haffineCount :
      ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector :=
    Wsector.WX_MASTER_TO_AFFINE_TAIL_PRIME_COUNT hahvr
  have hDickson : CHALLENGER_DICKSON :=
    ArithmeticSpecialisations.AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
      haffineCount

  have htwinGP : ArithmeticSpecialisations.TwinGPTailSector :=
    Wsector.WX_MASTER_TO_TWIN_GP_TAIL hahvr
  have hTPC : CHALLENGER_TWIN_PRIME :=
    ArithmeticSpecialisations.TWIN_GP_TAIL_TO_TPC htwinGP

  have hgoldPositive :
      ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector :=
    Wsector.WX_MASTER_TO_GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE hahvr
  have hGoldbach : CHALLENGER_STRONG_GOLDBACH :=
    ArithmeticSpecialisations.GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      hgoldPositive

  have hUniversalRH : CHALLENGER_UNIVERSAL_RH U :=
    Wspectral.WX_ZERO_LINE_TO_UNIVERSAL_RH hzero
  have hAHVRPNT : CHALLENGER_AHVRPNT :=
    Wspectral.WX_ONE_POINT_TO_AHVRPNT hone
  have hHardyLittlewood : CHALLENGER_HARDY_LITTLEWOOD :=
    hfixed

  exact
    ⟨hmaster,
      ⟨hUniversalRH,
        ⟨hAHVRPNT,
          ⟨hDickson,
            ⟨hHardyLittlewood,
              ⟨hTPC, hGoldbach⟩⟩⟩⟩⟩⟩

#print axioms MasterPackage.REGISTERED_AX_CHALLENGER_THEOREM_PACKAGE

/-!
## Fully theoremic Challenger exit

All six named Challenger exits are now theoremic.  The only remaining WX layer
is the master-to-specialisation identification itself.
-/

abbrev REGISTERED_MASTER_IDENTITY :
    LanglandsAssembly.ATierGrandRHStructural.IdentityPackage :=
  REGISTERED_AX_INPUTS.AX_CAYLEY_STRUCTURAL.endpoint

structure FullSectorWorkInputs
    (U : UniversalCompletedLFamily) (F : Formulations) : Prop where
  WX_MASTER_TO_ZERO_LINE :
    F.ahvr →
      SpectralSpecialisations.ZeroLineSector REGISTERED_MASTER_IDENTITY U
  WX_MASTER_TO_ONE_POINT :
    F.ahvr → SpectralSpecialisations.OnePointSector
  WX_MASTER_TO_AFFINE_HARDY_LITTLEWOOD :
    F.ahvr → ArithmeticSpecialisations.AffineSector
  WX_MASTER_TO_AFFINE_TAIL_PRIME_COUNT :
    F.ahvr → ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector
  WX_MASTER_TO_TWIN_GP_TAIL :
    F.ahvr → ArithmeticSpecialisations.TwinGPTailSector
  WX_MASTER_TO_GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE :
    F.ahvr → ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector

/--
Current sharpest source-level capstone.  AX inputs are exactly the registered
A-Tierable project endpoints.  Every Challenger follows by a proved
specialisation exit; no Challenger-side WX argument remains.
-/
theorem REGISTERED_AX_FULL_THEOREMIC_CHALLENGER_PACKAGE
    (U : UniversalCompletedLFamily)
    (F : Formulations)
    (A : MasterEquivalenceAtlas F)
    (Wmaster : MasterCorrelationWorkInput F)
    (Wsector : FullSectorWorkInputs U F) :
    MASTER_PACKAGE F ∧ CHALLENGERS U := by
  have hahvr : F.ahvr :=
    Wmaster.WX_AX_TO_MASTER_AHVR REGISTERED_AX_INPUTS
  have hmaster : MASTER_PACKAGE F :=
    MASTER_PACKAGE_OF_AHVR F A hahvr

  have hzero :
      SpectralSpecialisations.ZeroLineSector REGISTERED_MASTER_IDENTITY U :=
    Wsector.WX_MASTER_TO_ZERO_LINE hahvr
  have hone : SpectralSpecialisations.OnePointSector :=
    Wsector.WX_MASTER_TO_ONE_POINT hahvr

  have haffineHL : ArithmeticSpecialisations.AffineSector :=
    Wsector.WX_MASTER_TO_AFFINE_HARDY_LITTLEWOOD hahvr
  have hfixed : ArithmeticSpecialisations.FixedShiftSector :=
    ArithmeticSpecialisations.AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT haffineHL

  have haffineCount :
      ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector :=
    Wsector.WX_MASTER_TO_AFFINE_TAIL_PRIME_COUNT hahvr
  have hDickson : CHALLENGER_DICKSON :=
    ArithmeticSpecialisations.AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
      haffineCount

  have htwinGP : ArithmeticSpecialisations.TwinGPTailSector :=
    Wsector.WX_MASTER_TO_TWIN_GP_TAIL hahvr
  have hTPC : CHALLENGER_TWIN_PRIME :=
    ArithmeticSpecialisations.TWIN_GP_TAIL_TO_TPC htwinGP

  have hgoldPositive :
      ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector :=
    Wsector.WX_MASTER_TO_GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE hahvr
  have hGoldbach : CHALLENGER_STRONG_GOLDBACH :=
    ArithmeticSpecialisations.GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      hgoldPositive

  have hUniversalRH : CHALLENGER_UNIVERSAL_RH U :=
    SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH
      REGISTERED_MASTER_IDENTITY U hzero
  have hAHVRPNT : CHALLENGER_AHVRPNT :=
    SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT hone
  have hHardyLittlewood : CHALLENGER_HARDY_LITTLEWOOD :=
    hfixed

  exact
    ⟨hmaster,
      ⟨hUniversalRH,
        ⟨hAHVRPNT,
          ⟨hDickson,
            ⟨hHardyLittlewood,
              ⟨hTPC, hGoldbach⟩⟩⟩⟩⟩⟩

#print axioms MasterPackage.REGISTERED_AX_FULL_THEOREMIC_CHALLENGER_PACKAGE

/-!
## Canonical two-WX front door

The architecture is now compressed to exactly two unresolved inputs:

1. `WX_MASTER_AHVR`: the concrete AHVR correlation-completion formulation;
2. `WX_MASTER_EQUIVALENCE_ATLAS`: equivalence of that AHVR face with the
   GP/HVR/BKQR/Herglotz formulations.

All registered A-Tierable project endpoints remain in the explicit AX bundle,
and every Challenger exit is a theorem.
-/

/-- Four non-AHVR formulations paired with the concrete registered AHVR face. -/
def REGISTERED_FORMULATIONS
    (U : UniversalCompletedLFamily)
    (gp hvr bkqr herglotz : Prop) : Formulations where
  ahvr := AHVRMasterFormulation U REGISTERED_AX_INPUTS
  gp := gp
  hvr := hvr
  bkqr := bkqr
  herglotz := herglotz

/-- Explicit WX wrapper for the still-conjectural five-formulation equivalence. -/
structure MasterEquivalenceWorkInput
    (F : Formulations) : Prop where
  WX_MASTER_EQUIVALENCE_ATLAS :
    MasterEquivalenceAtlas F

/--
Canonical source-level theorem package.

The AX layer is fixed to the registered A-Tierable endpoint batch.  The only
new mathematical assumptions are the concrete AHVR master formulation and its
equivalence atlas with GP/HVR/BKQR/Herglotz.  All six Challengers are then
theoremic consequences.
-/
theorem REGISTERED_AX_TWO_WX_MASTER_PACKAGE_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (gp hvr bkqr herglotz : Prop)
    (WX_MASTER_AHVR :
      AHVRMasterFormulation U REGISTERED_AX_INPUTS)
    (WX_EQUIVALENCE :
      MasterEquivalenceWorkInput
        (REGISTERED_FORMULATIONS U gp hvr bkqr herglotz)) :
    MASTER_PACKAGE (REGISTERED_FORMULATIONS U gp hvr bkqr herglotz) ∧
      CHALLENGERS U := by
  let F := REGISTERED_FORMULATIONS U gp hvr bkqr herglotz
  have hahvr : F.ahvr := WX_MASTER_AHVR
  have hmaster : MASTER_PACKAGE F :=
    MASTER_PACKAGE_OF_AHVR F
      WX_EQUIVALENCE.WX_MASTER_EQUIVALENCE_ATLAS hahvr
  have hchallengers : CHALLENGERS U :=
    AHVR_MASTER_FORMULATION_DEFEATS_CHALLENGERS
      U REGISTERED_AX_INPUTS WX_MASTER_AHVR
  exact ⟨hmaster, hchallengers⟩

#print axioms MasterPackage.REGISTERED_AX_TWO_WX_MASTER_PACKAGE_DEFEATS_CHALLENGERS

#print axioms MasterPackage.REGISTERED_AX_MASTER_PACKAGE_DEFEATS_CHALLENGERS

end MasterPackage
