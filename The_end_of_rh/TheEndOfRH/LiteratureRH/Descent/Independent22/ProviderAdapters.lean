import TheEndOfRH.LiteratureRH.Descent.Independent22.main
import TheEndOfRH.LiteratureRH.Descent.Registry22
import TheEndOfRH.LiteratureRH.Descent.EllipticReuse
import TheEndOfRH.LiteratureRH.Descent.ArtinProviders
import TheEndOfRH.LiteratureRH.Descent.WeilDual

/-! Optional constructors for the independent inputs. There is no import
from any numbered leaf into another. Shared witnesses are used here only. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.ProviderAdapters
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- For simultaneous use only. An all-fields continuation supplies the
two restricted field classes without any extra equality of families. -/
structure Shared (R : Registry) : Prop where
  rh05 : RH05.Gap
  rh06 : RH06.Gap
  rh07 : RH07.Gap
  rh08 : RH08.Gap R.artinHolomorphy
  rh09 : RH09.Gap R.algebraicWeil
  rh10 : RH10.Gap
  rh11 : RH11.Gap
  rh12 : RH12.Gap R.symmetricPower
  rh13 : RH13.Gap R.ellipticTRCM
  rh14 : RH14.Gap R.tensorAndTwists
  rh15 : RH15.Gap R.modular
  rh16 : RH16.Gap R.rankinSelberg
  rh17 : RH17.Gap R.automorphic
  rh18 : RH18.Gap
  rh19 : RH19.Gap R.motivic
  rh20 : RH20.Gap R.selberg
  rh21 : RH21.Gap R.finiteFieldWeil

variable {R : Registry}

theorem expand (p : Shared R) : Gaps R where
  rh03 := fun K _ _ _ => p.rh05 K
  rh04 := fun K _ _ _ => p.rh05 K
  rh05 := p.rh05
  rh06 := p.rh06
  rh07 := p.rh07
  rh08 := p.rh08
  rh09 := p.rh09
  rh10 := p.rh10
  rh11 := p.rh11
  rh12 := p.rh12
  rh13 := p.rh13
  rh14 := p.rh14
  rh15 := p.rh15
  rh16 := p.rh16
  rh17 := p.rh17
  rh18 := p.rh18
  rh19 := p.rh19
  rh20 := p.rh20
  rh21 := p.rh21

theorem shared_iff : Shared R ↔ Gaps R :=
  ⟨expand, fun p => ⟨p.rh05, p.rh06, p.rh07, p.rh08, p.rh09, p.rh10, p.rh11, p.rh12,
    p.rh13, p.rh14, p.rh15, p.rh16, p.rh17, p.rh18, p.rh19, p.rh20, p.rh21⟩⟩

theorem all_iff (m : Alignment R) (p : Shared R) :
    AllStatements R ↔ UNIVERSAL_RH selectedUniversal :=
  iff_urh R m (expand p)

theorem artin_iff (A : ArtinHolomorphyData) (hu : UNIVERSAL_RH selectedUniversal) :
    RH08.Gap A ↔ CX_RH08 A :=
  ArtinProviders.provider_iff (A := A) hu

variable {G : CompletedFamily}

/-- Choose the product factorization separately for each completed family. -/
theorem completed (p : Registry22.Route selectedFamilies G) :
    CompletedCover selectedUniversal G := by
  cases p with
  | finitePart h => exact ProductBridge.cover h
      (canonicalFiniteHeckeCover literalDirichletFamily selectedFamilies)
  | generalPart h => exact ProductBridge.hecke selectedFamilies h
  | motivicPart h => exact ProductBridge.motivic selectedFamilies h

theorem unitary (p : Registry22.Route selectedFamilies G)
    (w : ∀ L, G.weight L = 0) : UnitaryCover selectedUniversal G :=
  ⟨completed p, w⟩

theorem curve (r : EllipticReuse.Represents G)
    (p : Registry22.Route selectedFamilies G) : RH11.Gap :=
  EllipticReuse.provider r (completed p)

theorem firstPower {S : SymmetricPowerFamily} (p : EllipticReuse.FirstPower S)
    (c : CompletedCover selectedUniversal S.completed) : RH11.Gap :=
  EllipticReuse.provider (EllipticReuse.represents_first p) c

/-- Use a zero already present in the selected family. The geometric
condition carries the norm identity. A line point alone cannot supply it. -/
theorem weil {W : WeilFamily} (hu : UNIVERSAL_RH selectedUniversal)
    (mark : ∃ (M : selectedUniversal.Object) (z : ℂ), selectedUniversal.nontrivialZero M z)
    (p : ProviderRH21.Squared W) : RH21.Gap W := by
  obtain ⟨M,z,hz⟩ := mark
  exact ProviderRH21.provider (U := selectedUniversal) p M z hz (hu M z hz)

theorem weil_dual {W : WeilFamily} (hu : UNIVERSAL_RH selectedUniversal)
    (mark : ∃ (M : selectedUniversal.Object) (z : ℂ), selectedUniversal.nontrivialZero M z)
    (d : WeilDual.Dual W) (u : WeilDual.Upper W) : RH21.Gap W :=
  weil hu mark (ProviderRH21.descent.mp (WeilDual.purity d u))

/-- The earlier registry is sufficient. No old seed is imposed on the
individual spines. URH is used here to align a marked point in RH21. -/
theorem of_inputs (P : Registry22.Inputs selectedFamilies R)
    (hu : UNIVERSAL_RH selectedUniversal) : Alignment R ∧ Shared R := by
  have ha : Alignment R := ⟨P.matching.finite, P.artinMatch, P.matching.general,
    P.matching.langlands, P.matching.universal⟩
  have a := P.regularity
  have e := P.elliptic
  rw [P.matching.universal] at a e
  have c := Registry22.carriers P.seed
  obtain ⟨M,hM⟩ := Registry22.marked P.seed
  refine ⟨ha, ?_⟩
  exact {
    rh05 := P.continuations
    rh06 := c.1.inhabited
    rh07 := RH07.of_brauer P.seed.brauer ⟨P.seed.label⟩
    rh08 := ⟨a⟩
    rh09 := unitary P.algebraic P.algebraicWeight
    rh10 := c.2.2.1.inhabited
    rh11 := e
    rh12 := completed P.symm
    rh13 := ⟨completed P.trcm, P.trcmWeight⟩
    rh14 := completed P.tensor
    rh15 := unitary P.modular P.modularWeight
    rh16 := unitary P.rankin P.rankinWeight
    rh17 := unitary P.autoData P.autoWeight
    rh18 := c.2.2.2
    rh19 := completed P.motivic
    rh20 := unitary P.selberg P.selbergWeight
    rh21 := weil hu ⟨M, P.seed.point, hM⟩ (Frobenius.squared P.geometry) }

#print axioms shared_iff
#print axioms all_iff
#print axioms artin_iff
#print axioms firstPower
#print axioms curve
#print axioms weil_dual
#print axioms of_inputs
end TheEndOfRH.LiteratureRH.Descent.Independent22.ProviderAdapters
