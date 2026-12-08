import FactorExtremaMonsterCanonicalExact

/-!
# Terminal factor-extrema Monster theorem package

This module consolidates the receiver-free pointwise, universal, and exact
canonical roots into one zero-input proposition-valued package.

The terminal package records:

* the original conjunction-valued universal theorem;
* the named-certificate universal theorem;
* the exact-canonical universal theorem;
* pointwise equivalence of conjunction and named-certificate forms;
* pointwise equivalence of exact-canonical and named-certificate forms;
* universal equivalence of exact-canonical and named-certificate forms.

No new mathematical premise is introduced.  The module is a root assembly of
already proved receiver-free declarations.  Prepared source is not a native
work pass, final certification, database admission, or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- Exact-canonical and named-certificate pointwise formulations are
logically equivalent for every nontrivial integer. -/
theorem EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE {n : ℕ}
    (hn : 1 < n) :
    ExactCanonicalMonsterNormalForm n ↔ ConcreteMonsterCertificate n :=
  (EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL (n := n)).trans
    (CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE hn)

/-- The two zero-input universal formulations are equivalent without any
additional assumption. -/
theorem UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CERTIFICATE :
    UniversalExactCanonicalMonsterTheory ↔
      UniversalConcreteMonsterCertificateTheory :=
  UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CANONICAL.trans
    UNIVERSAL_CANONICAL_MONSTER_IFF_CERTIFICATE

/-- Final receiver-free theorem package.  Every field is an unconditional
previously proved root or an equivalence between such roots. -/
structure MonsterTerminalPackage : Prop where
  universalPackage : UniversalConcreteMonsterTheory
  universalCertificate : UniversalConcreteMonsterCertificateTheory
  universalExactCanonical : UniversalExactCanonicalMonsterTheory
  packageIffCertificate :
    ∀ n : ℕ, ConcreteMonsterPackage n ↔ ConcreteMonsterCertificate n
  exactCanonicalIffCertificate :
    ∀ n : ℕ, 1 < n →
      (ExactCanonicalMonsterNormalForm n ↔ ConcreteMonsterCertificate n)
  universalExactCanonicalIffCertificate :
    UniversalExactCanonicalMonsterTheory ↔
      UniversalConcreteMonsterCertificateTheory

/-- One zero-input terminal root containing the full pointwise/universal and
exact-canonical Monster theorem chain. -/
theorem MONSTER_THEOREM_TERMINAL_ROOT : MonsterTerminalPackage where
  universalPackage := UNIVERSAL_MONSTER_THEOREM
  universalCertificate := MONSTER_THEOREM_UNIVERSAL_ROOT
  universalExactCanonical := MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT
  packageIffCertificate := CONCRETE_MONSTER_PACKAGE_IFF_CERTIFICATE
  exactCanonicalIffCertificate := by
    intro n hn
    exact EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE hn
  universalExactCanonicalIffCertificate :=
    UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CERTIFICATE

/-- Pointwise readout of the terminal root in all three normal forms. -/
theorem MONSTER_THEOREM_TERMINAL_POINTWISE {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n ∧
      ConcreteMonsterCertificate n ∧
      ExactCanonicalMonsterNormalForm n := by
  refine ⟨MONSTER_THEOREM_TERMINAL_ROOT.universalPackage n hn,
    MONSTER_THEOREM_TERMINAL_ROOT.universalCertificate n hn,
    MONSTER_THEOREM_TERMINAL_ROOT.universalExactCanonical n hn⟩

end Monster
end FactorExtrema
