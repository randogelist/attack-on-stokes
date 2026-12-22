import TheEndOfRH.LiteratureRH.Descent.main
import UniversalRH.AxiomaticContext

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent.CanonicalProviders

open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Keep the represented data arbitrary in the structural proofs. -/
abbrev root (F : RHFamilyData) : UniversalCompletedLFamily :=
  canonicalDownwardFamily literalDirichletFamily F

theorem root_nonempty (F : RHFamilyData) : Nonempty (root F).Object := by
  let D : PrimitiveDirichletFactor :=
    ⟨1, inferInstance, (1 : DirichletCharacter ℂ 1),
      DirichletCharacter.isPrimitive_one_level_one⟩
  exact ⟨taggedFamilyInclusion
    (downwardTagFamily literalDirichletFamily F) .dirichlet D⟩

theorem dirichlet (F : RHFamilyData) :
    ZeroCover literalDirichletFamily (root F) :=
  canonicalDirichletCover literalDirichletFamily F

theorem dedekindZero (F : RHFamilyData)
    (K : Type) [Field K] [NumberField K] (f : DedekindContinuation K)
    (s : ℂ) (hs : InCriticalStrip s) (hz : f.value s = 0) :
    ∃ M : (root F).Object, (root F).nontrivialZero M s :=
  canonicalLiteralDedekindCover literalDirichletFamily F
    f.toLiteralValue s (show InCriticalStrip s ∧ f.value s = 0 from ⟨hs, hz⟩)

theorem dedekind_iff (F : RHFamilyData) :
    DedekindCover (root F) ↔ AllDedekindContinuationsExist := by
  constructor
  · intro C
    exact C.existsContinuation
  · intro E
    exact ⟨E, dedekindZero F⟩

theorem finite_iff (F : RHFamilyData) :
    StripCover (root F) F.finiteHecke ↔ Nonempty F.finiteHecke.Object :=
  ⟨fun C => C.inhabited,
    fun h => ⟨h, canonicalFiniteHeckeCover literalDirichletFamily F⟩⟩

theorem general_iff (F : RHFamilyData) :
    StripCover (root F) F.hecke ↔ Nonempty F.hecke.Object :=
  ⟨fun C => C.inhabited,
    fun h => ⟨h, canonicalGeneralHeckeCover literalDirichletFamily F⟩⟩

theorem grand (F : RHFamilyData) :
    ZeroCover (grandMarked F.grand) (root F) :=
  canonicalGrandCover literalDirichletFamily F

/-- Transfer a completed-family cover through any represented sector. -/
theorem liftCompleted {V U : UniversalCompletedLFamily} {G : CompletedFamily}
    (C : CompletedCover V G) (Z : ZeroCover V U) : CompletedCover U G := by
  refine ⟨C.inhabited, ?_⟩
  intro L s hr hz
  obtain ⟨M, hM⟩ := C.cover L s hr hz
  exact Z M _ hM

theorem viaMotivic (F : RHFamilyData) {G : CompletedFamily}
    (C : CompletedCover F.motivic.marked G) : CompletedCover (root F) G :=
  liftCompleted C (canonicalMotivicCover literalDirichletFamily F)

theorem viaGrand (F : RHFamilyData) {G : CompletedFamily}
    (C : CompletedCover (grandMarked F.grand) G) : CompletedCover (root F) G :=
  liftCompleted C (grand F)

/-- A signed Artin order can be nonzero only over a zero of a Hecke factor.
This support implication uses no zero-line hypothesis. -/
theorem artinSupport (F : RHFamilyData)
    (B : BrauerOrderSupply F.finiteHecke F.artin)
    (L : F.artin.Object) (s : ℂ) (hs : InCriticalStrip s)
    (hn : F.artin.signedOrder L s ≠ 0) :
    ∃ M : (root F).Object, (root F).nontrivialZero M s := by
  classical
  by_contra h
  apply hn
  rw [B.signed_identity L s hs]
  apply Finset.sum_eq_zero
  intro i _
  have ho : B.heckeOrder (B.factor L i) s = 0 := by
    by_contra hne
    exact h (canonicalFiniteHeckeCover literalDirichletFamily F
      (B.factor L i) s (show InCriticalStrip s ∧ F.finiteHecke.value (B.factor L i) s = 0 from
        ⟨hs, B.order_readout (B.factor L i) s hs hne⟩))
  rw [ho, mul_zero]

/-- RH07 alone needs no separate witness inhabiting the finite Hecke family. -/
theorem artin_iff (F : RHFamilyData)
    (B : BrauerOrderSupply F.finiteHecke F.artin) (hu : UNIVERSAL_RH (root F)) :
    CX_RH07 F.artin ↔ Nonempty F.artin.Object := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro L s hs hn
  obtain ⟨M, hM⟩ := artinSupport F B L s hs hn
  exact hu M s hM

/-- The three literal or root statements with no extra provider premise. -/
theorem direct (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    CX_RH01 ∧ CX_RH02 ∧ CX_RH22 (root F) :=
  ⟨URH_to_CX_RH01 (dirichlet F) hu, URH_to_CX_RH02 (dirichlet F) hu,
    URH_to_CX_RH22 (root_nonempty F) hu⟩

theorem selected_direct (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH01 ∧ CX_RH02 ∧ CX_RH22 selectedUniversal :=
  direct selectedFamilies hu

theorem selected_reductions (hu : UNIVERSAL_RH selectedUniversal) :
    (CX_RH05 ↔ AllDedekindContinuationsExist) ∧
    (CX_RH06 selectedFamilies.finiteHecke ↔ Nonempty selectedFamilies.finiteHecke.Object) ∧
    (CX_RH10 selectedFamilies.hecke ↔ Nonempty selectedFamilies.hecke.Object) ∧
    (CX_RH18 selectedFamilies.grand ↔ Nonempty selectedFamilies.grand.Datum) := by
  refine ⟨⟨?_, ?_⟩, ⟨fun h => h.1, ?_⟩, ⟨fun h => h.1, ?_⟩, ⟨fun h => h.1, ?_⟩⟩
  · intro h K _ _
    exact (h K).1
  · exact fun E => URH_to_CX_RH05 ((dedekind_iff selectedFamilies).2 E) hu
  · exact fun h => URH_to_CX_RH06 ((finite_iff selectedFamilies).2 h) hu
  · exact fun h => URH_to_CX_RH10 ((general_iff selectedFamilies).2 h) hu
  · exact fun h => URH_to_CX_RH18 (grand selectedFamilies) h hu

theorem selected_dedekind (E : AllDedekindContinuationsExist)
    (hu : UNIVERSAL_RH selectedUniversal) : CX_RH03 ∧ CX_RH04 ∧ CX_RH05 := by
  have h := (selected_reductions hu).1.mpr E
  exact ⟨RH03_of_RH05 h, RH04_of_RH05 h, h⟩

/-- Explicit matches for an existing registry. No registry field is replaced. -/
structure Matches (F : RHFamilyData) (R : Registry) : Prop where
  universal : R.universal = root F
  finite : R.finiteHecke = F.finiteHecke
  general : R.unitaryHecke = F.hecke
  langlands : R.grand = F.grand

/-- Only the residual data are requested. No assumed RH endpoint is a field. -/
structure Remaining (R : Registry) where
  continuations : AllDedekindContinuationsExist
  finiteWitness : Nonempty R.finiteHecke.Object
  generalWitness : Nonempty R.unitaryHecke.Object
  grandWitness : Nonempty R.grand.Datum
  brauer : BrauerOrderSupply R.finiteHecke R.artin
  artinNonempty : Nonempty R.artin.Object
  artinRegularity : ArtinRegularitySupply R.universal R.artinHolomorphy
  algebraicWeil : UnitaryCover R.universal R.algebraicWeil
  elliptic : EllipticCover R.universal
  symmetricPower : CompletedCover R.universal R.symmetricPower.completed
  ellipticTRCM : CompletedCover R.universal R.ellipticTRCM
  ellipticTRCMWeight : ∀ L, R.ellipticTRCM.weight L = 1
  tensorAndTwists : CompletedCover R.universal R.tensorAndTwists
  modular : UnitaryCover R.universal R.modular
  rankinSelberg : UnitaryCover R.universal R.rankinSelberg
  automorphic : UnitaryCover R.universal R.automorphic
  motivic : CompletedCover R.universal R.motivic
  selberg : UnitaryCover R.universal R.selberg
  finiteFieldWeil : WeilSpectralCover R.universal R.finiteFieldWeil

def assemble {F : RHFamilyData} {R : Registry} (M : Matches F R)
    (P : Remaining R) : DescentProviders R where
  dirichlet := by rw [M.universal]; exact dirichlet F
  dedekind := by rw [M.universal]; exact (dedekind_iff F).2 P.continuations
  finiteHecke := ⟨P.finiteWitness, by
    rw [M.universal, M.finite]
    exact canonicalFiniteHeckeCover literalDirichletFamily F⟩
  brauer := P.brauer
  artinNonempty := P.artinNonempty
  artinRegularity := P.artinRegularity
  algebraicWeil := P.algebraicWeil
  unitaryHecke := ⟨P.generalWitness, by
    rw [M.universal, M.general]
    exact canonicalGeneralHeckeCover literalDirichletFamily F⟩
  elliptic := P.elliptic
  symmetricPower := P.symmetricPower
  ellipticTRCM := P.ellipticTRCM
  ellipticTRCMWeight := P.ellipticTRCMWeight
  tensorAndTwists := P.tensorAndTwists
  modular := P.modular
  rankinSelberg := P.rankinSelberg
  automorphic := P.automorphic
  grand := by rw [M.universal, M.langlands]; exact grand F
  grandNonempty := P.grandWitness
  motivic := P.motivic
  selberg := P.selberg
  finiteFieldWeil := P.finiteFieldWeil
  universalNonempty := by rw [M.universal]; exact root_nonempty F

theorem selected_all {R : Registry} (M : Matches selectedFamilies R)
    (P : Remaining R) (hu : UNIVERSAL_RH selectedUniversal) : AllStatements R := by
  apply URH_to_each R (assemble M P)
  rw [M.universal]
  exact hu

#print axioms root_nonempty
#print axioms direct
#print axioms selected_direct
#print axioms selected_reductions
#print axioms artinSupport
#print axioms selected_all

end TheEndOfRH.LiteratureRH.Descent.CanonicalProviders
