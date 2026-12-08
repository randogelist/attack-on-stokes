import FactorExtremaMonsterUniversal

/-!
# Work check for the universal factor-extrema Monster capstone

This target checks the conjunction/certificate equivalence, the universal
pointwise closure, and the zero-input named-certificate root.

Native success is a scoped work pass, not final certification or A-Tier
promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace UniversalWorkCheck

example : UniversalConcreteMonsterTheory :=
  UNIVERSAL_MONSTER_THEOREM

example : UniversalConcreteMonsterCertificateTheory :=
  MONSTER_THEOREM_UNIVERSAL_ROOT

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  UNIVERSAL_MONSTER_THEOREM n hn

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterCertificate n :=
  MONSTER_THEOREM_UNIVERSAL_ROOT n hn

example (n : ℕ) :
    ConcreteMonsterPackage n ↔ ConcreteMonsterCertificate n :=
  CONCRETE_MONSTER_PACKAGE_IFF_CERTIFICATE n

end UniversalWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.UniversalConcreteMonsterTheory
#check @FactorExtrema.Monster.UniversalConcreteMonsterCertificateTheory
#check @FactorExtrema.Monster.concreteMonsterCertificate_of_package
#check @FactorExtrema.Monster.concreteMonsterPackage_of_certificate
#check @FactorExtrema.Monster.CONCRETE_MONSTER_PACKAGE_IFF_CERTIFICATE
#check @FactorExtrema.Monster.UNIVERSAL_MONSTER_THEOREM
#check @FactorExtrema.Monster.MONSTER_THEOREM_UNIVERSAL_ROOT
#check @FactorExtrema.Monster.UNIVERSAL_MONSTER_THEORY_IFF_CERTIFICATE

#print axioms FactorExtrema.Monster.concreteMonsterCertificate_of_package
#print axioms FactorExtrema.Monster.concreteMonsterPackage_of_certificate
#print axioms FactorExtrema.Monster.CONCRETE_MONSTER_PACKAGE_IFF_CERTIFICATE
#print axioms FactorExtrema.Monster.UNIVERSAL_MONSTER_THEOREM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_UNIVERSAL_ROOT
#print axioms FactorExtrema.Monster.UNIVERSAL_MONSTER_THEORY_IFF_CERTIFICATE
