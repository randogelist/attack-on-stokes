import AttackOnTPC.ConjecturalClosureCore
import AttackOnTPC.AxiomaticReceiver

set_option autoImplicit false
noncomputable section

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.AxiomaticReceiver
open AttackOnTPC.ShiftedHausdorff

namespace AttackOnTPC.ConjecturalClosure

/-!
Attach the consecutive TPC closure chain to the literal project anchor.
The two analytic reconstruction obligations remain separate from the
truth of any TPC closure node. No research axiom is declared here.
-/

/-- A closure on the existing AHVRPNT ordered anchor, with no TPC conjunct. -/
def OrderedProjectClosure (χ : DirichletCharacter ℂ 1) : Prop :=
  ∃ H : OrderedAnchor χ, H.value = criticalAnchor χ ∧
    CofinalSpectralPairs χ H.value

/-- Background required to transport the arithmetic nodes to this anchor. -/
def ProjectReconstruction (χ : DirichletCharacter ℂ 1) : Prop :=
  AnchorCutoffLimit χ ∧ AnchorRatioLimit χ

theorem CANONICAL_EDGE_IFF_SPECTRAL_PAIRS
    (χ : DirichletCharacter ℂ 1) (hRatio : AnchorRatioLimit χ) :
    EdgeSaturation canonicalReadout ↔
      CofinalSpectralPairs χ (criticalAnchor χ) :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION
    canonicalReadout canonicalReadout_exact).symm.trans
      (TPC_IFF_COFINAL_SPECTRAL_PAIRS_OF_RATIO_LIMIT χ hRatio)

theorem SPECTRAL_PAIRS_IFF_ORDERED_PROJECT
    (χ : DirichletCharacter ℂ 1)
    (hAHVR : SharpReconstruction χ) (hCutoff : AnchorCutoffLimit χ) :
    CofinalSpectralPairs χ (criticalAnchor χ) ↔ OrderedProjectClosure χ := by
  constructor
  · intro hPairs
    refine ⟨anchorOfCutoffLimit χ hAHVR hCutoff, rfl, ?_⟩
    change CofinalSpectralPairs χ (criticalAnchor χ)
    exact hPairs
  · rintro ⟨H, hValue, hPairs⟩
    rw [hValue] at hPairs
    exact hPairs

theorem TPC_IFF_ORDERED_PROJECT
    (χ : DirichletCharacter ℂ 1)
    (hAHVR : SharpReconstruction χ)
    (hCutoff : AnchorCutoffLimit χ) (hRatio : AnchorRatioLimit χ) :
    TwinPrimeConjecture ↔ OrderedProjectClosure χ :=
  (TPC_IFF_COFINAL_SPECTRAL_PAIRS_OF_RATIO_LIMIT χ hRatio).trans
    (SPECTRAL_PAIRS_IFF_ORDERED_PROJECT χ hAHVR hCutoff)

/-- The project attachment is a pair of adjacent equivalences, together
with the arithmetic chain and its useful end-to-end equivalence. -/
structure ProjectClosureChain (χ : DirichletCharacter ℂ 1) : Prop where
  arithmetic : ClosureChain canonicalReadout
  edge_spectral_pairs : EdgeSaturation canonicalReadout ↔
    CofinalSpectralPairs χ (criticalAnchor χ)
  spectral_pairs_project :
    CofinalSpectralPairs χ (criticalAnchor χ) ↔ OrderedProjectClosure χ
  tpc_project : TwinPrimeConjecture ↔ OrderedProjectClosure χ

theorem PROJECT_CLOSURE_CHAIN
    (χ : DirichletCharacter ℂ 1) (hAHVR : SharpReconstruction χ)
    (hReconstruction : ProjectReconstruction χ) : ProjectClosureChain χ where
  arithmetic := CANONICAL_CLOSURE_CHAIN
  edge_spectral_pairs := CANONICAL_EDGE_IFF_SPECTRAL_PAIRS χ hReconstruction.2
  spectral_pairs_project :=
    SPECTRAL_PAIRS_IFF_ORDERED_PROJECT χ hAHVR hReconstruction.1
  tpc_project := TPC_IFF_ORDERED_PROJECT
    χ hAHVR hReconstruction.1 hReconstruction.2

theorem AHVRPNT_PROJECT_CLOSURE_CHAIN
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hReconstruction : ProjectReconstruction χ) : ProjectClosureChain χ :=
  PROJECT_CLOSURE_CHAIN χ (hAHVR 1 χ hχ) hReconstruction

def principalCharacter : DirichletCharacter ℂ 1 := 1

/-- Open reconstruction bridge. Fixed-test AHVRPNT alone is not asserted
to prove either expanding-cutoff control or normalized Abel matching. -/
def PrincipalReconstructionConjecture : Prop :=
  SharpReconstruction principalCharacter → ProjectReconstruction principalCharacter

/-- Open shifted-pair bridge on the literal project object. This is the
remaining arithmetic closure; it is not a reformulation of AHVRPNT alone. -/
def PrincipalProjectClosureConjecture : Prop :=
  SharpReconstruction principalCharacter →
    ProjectReconstruction principalCharacter → OrderedProjectClosure principalCharacter

/-- Explicit-hypothesis receiver for both named conjectural bridges. -/
theorem TPC_OF_PROJECT_CONJECTURES
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hReconstruction : PrincipalReconstructionConjecture)
    (hClosure : PrincipalProjectClosureConjecture) : TwinPrimeConjecture := by
  have hSharp : SharpReconstruction principalCharacter :=
    hAHVR 1 principalCharacter DirichletCharacter.isPrimitive_one_level_one
  have hR : ProjectReconstruction principalCharacter := hReconstruction hSharp
  exact (TPC_IFF_ORDERED_PROJECT
    principalCharacter hSharp hR.1 hR.2).mpr (hClosure hSharp hR)

end AttackOnTPC.ConjecturalClosure
