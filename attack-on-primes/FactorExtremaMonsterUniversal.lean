import FactorExtremaMonsterConcrete

/-!
# Universal factor-extrema Monster capstone

The pointwise theorem `FactorExtrema.Monster.MONSTER_THEOREM` already closes
the concrete six-component package for every supplied nontrivial integer.
This module exposes the corresponding zero-input universal propositions and a
named-certificate normal form.

The module remains receiver-free: it imports the direct concrete root and does
not import `MonsterSpecification`, a gate typeclass, or the generic receiver.

Prepared source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- Universal conjunction-form Monster theory. -/
def UniversalConcreteMonsterTheory : Prop :=
  ∀ n : ℕ, 1 < n → ConcreteMonsterPackage n

/-- Universal named-certificate Monster theory. -/
def UniversalConcreteMonsterCertificateTheory : Prop :=
  ∀ n : ℕ, 1 < n → ConcreteMonsterCertificate n

/-- Convert the conjunction package into the named certificate without adding
any premise. -/
theorem concreteMonsterCertificate_of_package {n : ℕ}
    (h : ConcreteMonsterPackage n) :
    ConcreteMonsterCertificate n := by
  rcases h with ⟨hstructural, hleast, hgreatest, hbv, hspectral, hcollapse⟩
  exact {
    structural := hstructural
    leastPrimePeel := hleast
    greatestPrimePeel := hgreatest
    multiplicativeBVDescent := hbv
    arithmeticGeometrySpectral := hspectral
    explicitCollapse := hcollapse
  }

/-- Forget field names and recover the original conjunction package. -/
theorem concreteMonsterPackage_of_certificate {n : ℕ}
    (h : ConcreteMonsterCertificate n) :
    ConcreteMonsterPackage n :=
  ⟨h.structural,
    h.leastPrimePeel,
    h.greatestPrimePeel,
    h.multiplicativeBVDescent,
    h.arithmeticGeometrySpectral,
    h.explicitCollapse⟩

/-- The conjunction and named-field formulations are exactly equivalent. -/
theorem CONCRETE_MONSTER_PACKAGE_IFF_CERTIFICATE (n : ℕ) :
    ConcreteMonsterPackage n ↔ ConcreteMonsterCertificate n :=
  ⟨concreteMonsterCertificate_of_package,
    concreteMonsterPackage_of_certificate⟩

/-- Universal direct closure in conjunction form. -/
theorem UNIVERSAL_MONSTER_THEOREM :
    UniversalConcreteMonsterTheory := by
  intro n hn
  exact MONSTER_THEOREM hn

/-- Universal direct closure in named-certificate form. -/
theorem MONSTER_THEOREM_UNIVERSAL_ROOT :
    UniversalConcreteMonsterCertificateTheory := by
  intro n hn
  exact MONSTER_THEOREM_CERTIFICATE hn

/-- The two universal formulations are equivalent without any additional
mathematical assumption. -/
theorem UNIVERSAL_MONSTER_THEORY_IFF_CERTIFICATE :
    UniversalConcreteMonsterTheory ↔
      UniversalConcreteMonsterCertificateTheory := by
  constructor
  · intro h n hn
    exact concreteMonsterCertificate_of_package (h n hn)
  · intro h n hn
    exact concreteMonsterPackage_of_certificate (h n hn)

end Monster
end FactorExtrema
