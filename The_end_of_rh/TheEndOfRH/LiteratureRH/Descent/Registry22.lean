import TheEndOfRH.LiteratureRH.Descent.ProviderRH06
import TheEndOfRH.LiteratureRH.Descent.Providers12To21
import TheEndOfRH.LiteratureRH.Descent.Frobenius

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Registry22
open LanglandsAssembly CanonicalProviders

structure Seed (F : RHFamilyData) where
  brauer : BrauerOrderSupply F.finiteHecke F.artin
  productData : FiniteHeckeDedekindProduct F.dedekind F.finiteHecke
  toHecke : ZeroCover (dedekindMarked F.dedekind) F.hecke.marked
  toGrand : ZeroCover F.hecke.marked (grandMarked F.grand)
  label : F.artin.Object
  point : ℂ
  strip : InCriticalStrip point
  active : F.artin.signedOrder label point ≠ 0

variable {F : RHFamilyData} {R : Registry}

theorem carriers (S : Seed F) :
    StripCover (root F) F.finiteHecke ∧ Nonempty F.artin.Object ∧
    StripCover (root F) F.hecke ∧ Nonempty F.grand.Datum :=
  ProviderRH06.witnesses (F := F) S.brauer S.productData S.toHecke S.toGrand
    S.label S.point S.strip S.active

theorem marked (S : Seed F) :
    ∃ M : (root F).Object, (root F).nontrivialZero M S.point :=
  artinSupport F S.brauer S.label S.point S.strip S.active

/-- Choose one of three already covered sectors per completed family. -/
inductive Route (F : RHFamilyData) (G : CompletedFamily) where
  | finitePart (p : ProductBridge.Data F.finiteHecke G)
  | generalPart (p : ProductBridge.Data F.hecke G)
  | motivicPart (p : ProductBridge.Data F.motivic G)

theorem covered {G : CompletedFamily} (M : Matches F R) (p : Route F G) :
    CompletedCover R.universal G := by
  rw [M.universal]
  cases p with
  | finitePart h => exact ProductBridge.cover h (canonicalFiniteHeckeCover literalDirichletFamily F)
  | generalPart h => exact ProductBridge.hecke F h
  | motivicPart h => exact ProductBridge.motivic F h

/-- All identifications are explicit. -/
structure Inputs (F : RHFamilyData) (R : Registry) where
  matching : Matches F R
  artinMatch : R.artin = F.artin
  seed : Seed F
  continuations : AllDedekindContinuationsExist
  regularity : ArtinRegularitySupply R.universal R.artinHolomorphy
  elliptic : EllipticCover R.universal
  algebraic : Route F R.algebraicWeil
  algebraicWeight : ∀ L, R.algebraicWeil.weight L = 0
  symm : Route F R.symmetricPower.completed
  trcm : Route F R.ellipticTRCM
  trcmWeight : ∀ L, R.ellipticTRCM.weight L = 1
  tensor : Route F R.tensorAndTwists
  modular : Route F R.modular
  modularWeight : ∀ L, R.modular.weight L = 0
  rankin : Route F R.rankinSelberg
  rankinWeight : ∀ L, R.rankinSelberg.weight L = 0
  autoData : Route F R.automorphic
  autoWeight : ∀ L, R.automorphic.weight L = 0
  motivic : Route F R.motivic
  selberg : Route F R.selberg
  selbergWeight : ∀ L, R.selberg.weight L = 0
  geometry : Frobenius.Geometry R.finiteFieldWeil

theorem heckeCover (P : Inputs F R) : ZeroCover F.hecke.marked R.universal := by
  rw [P.matching.universal]
  exact (carriers P.seed).2.2.1.cover

/-- This constructor does not require URH. Its last premise is isolated
so the geometric argument can also be used independently. -/
def residual (P : Inputs F R) (W : WeilSpectralCover R.universal R.finiteFieldWeil) :
    Remaining R where
  continuations := P.continuations
  finiteWitness := by rw [P.matching.finite]; exact (carriers P.seed).1.inhabited
  generalWitness := by rw [P.matching.general]; exact (carriers P.seed).2.2.1.inhabited
  grandWitness := by rw [P.matching.langlands]; exact (carriers P.seed).2.2.2
  brauer := by rw [P.matching.finite, P.artinMatch]; exact P.seed.brauer
  artinNonempty := by rw [P.artinMatch]; exact (carriers P.seed).2.1
  artinRegularity := P.regularity
  algebraicWeil := ⟨covered P.matching P.algebraic, P.algebraicWeight⟩
  elliptic := P.elliptic
  symmetricPower := covered P.matching P.symm
  ellipticTRCM := covered P.matching P.trcm
  ellipticTRCMWeight := P.trcmWeight
  tensorAndTwists := covered P.matching P.tensor
  modular := ⟨covered P.matching P.modular, P.modularWeight⟩
  rankinSelberg := ⟨covered P.matching P.rankin, P.rankinWeight⟩
  automorphic := ⟨covered P.matching P.autoData, P.autoWeight⟩
  motivic := covered P.matching P.motivic
  selberg := ⟨covered P.matching P.selberg, P.selbergWeight⟩
  finiteFieldWeil := W

theorem all22 (P : Inputs F R) (hu : UNIVERSAL_RH R.universal) : AllStatements R := by
  have hm : ∃ M : R.universal.Object, R.universal.nontrivialZero M P.seed.point := by
    rw [P.matching.universal]
    exact marked P.seed
  obtain ⟨M, hM⟩ := hm
  have W : WeilSpectralCover R.universal R.finiteFieldWeil :=
    ProviderRH21.provider (U := R.universal) (Frobenius.squared P.geometry) M P.seed.point hM
      (hu M P.seed.point hM)
  exact URH_to_each R (assemble P.matching (residual P W)) hu

#print axioms carriers
#print axioms covered
#print axioms marked
#print axioms residual
#print axioms all22
end TheEndOfRH.LiteratureRH.Descent.Registry22
