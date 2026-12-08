import FactorExtremaMonsterTerminal

/-!
# Work check for the terminal Monster theorem package

This target forces elaboration of the two new equivalence bridges, the final
zero-input package, and its pointwise three-normal-form readout.

Native success is a scoped work pass, not final certification or A-Tier
promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace TerminalWorkCheck

example {n : ℕ} (hn : 1 < n) :
    ExactCanonicalMonsterNormalForm n ↔ ConcreteMonsterCertificate n :=
  EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE hn

example :
    UniversalExactCanonicalMonsterTheory ↔
      UniversalConcreteMonsterCertificateTheory :=
  UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CERTIFICATE

example : MonsterTerminalPackage :=
  MONSTER_THEOREM_TERMINAL_ROOT

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n ∧
      ConcreteMonsterCertificate n ∧
      ExactCanonicalMonsterNormalForm n :=
  MONSTER_THEOREM_TERMINAL_POINTWISE hn

example : UniversalConcreteMonsterTheory := by
  have h := MONSTER_THEOREM_TERMINAL_ROOT
  exact h.universalPackage

example : UniversalConcreteMonsterCertificateTheory := by
  have h := MONSTER_THEOREM_TERMINAL_ROOT
  exact h.universalCertificate

example : UniversalExactCanonicalMonsterTheory := by
  have h := MONSTER_THEOREM_TERMINAL_ROOT
  exact h.universalExactCanonical

end TerminalWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE
#check @FactorExtrema.Monster.UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CERTIFICATE
#check @FactorExtrema.Monster.MonsterTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT
#check @FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_POINTWISE

#print axioms FactorExtrema.Monster.EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE
#print axioms FactorExtrema.Monster.UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CERTIFICATE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_POINTWISE
