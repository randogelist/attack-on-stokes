import FactorExtremaMonsterTerminal

/-!
# Decisive work check for the factor-extrema Monster A-Tier candidate

This target checks the public pointwise theorem and the terminal zero-input root
in one receiver-free import chain. It explicitly requests axiom readouts for
the structural base, all five concrete gate proofs, the strict descent layer,
the direct public theorem, the canonical `Type` data records and their
proposition-valued `Nonempty` wrappers, the exact-canonical root, and the
terminal package.

A native exit-zero result for this target is still only a native work pass.
Final certification, database admission, binary publication, and A-Tier
promotion remain separate evidence stages.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace ATierWorkCheck

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterCertificate n :=
  MONSTER_THEOREM_CERTIFICATE hn

example {n : ℕ} (hn : 1 < n) :
    Nonempty (WellFoundedMultiplicativeBVDescentWitness n) :=
  (MONSTER_THEOREM_CERTIFICATE hn).multiplicativeBVDescent.2.2 hn

example {n : ℕ} (hn : 1 < n) :
    CanonicalMonsterNormalFormData n :=
  canonicalMonsterNormalFormData_of_certificate hn
    (MONSTER_THEOREM_CERTIFICATE hn)

example {n : ℕ} (hn : 1 < n) :
    CanonicalMonsterNormalForm n :=
  MONSTER_THEOREM_CANONICAL_NORMAL_FORM hn

example {n : ℕ} (hn : 1 < n) :
    ExactCanonicalMonsterNormalFormData n :=
  exactCanonicalMonsterNormalFormData_of_canonical
    (canonicalMonsterNormalFormData_of_certificate hn
      (MONSTER_THEOREM_CERTIFICATE hn))

example {n : ℕ} (hn : 1 < n) :
    ExactCanonicalMonsterNormalForm n :=
  MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM hn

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

end ATierWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.STRUCTURAL_FACTOR_EXTREMA
#check @FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
#check @FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
#check @FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
#check @FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
#check @FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
#check @FactorExtrema.Monster.primeList_prod_pos
#check @FactorExtrema.Monster.peelStep_next_lt_current_of_prime_factors
#check @FactorExtrema.Monster.peelStep_rank_drop_of_prime_factors
#check @FactorExtrema.Monster.wellFoundedMultiplicativeBVDescentWitness
#check @FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
#check @FactorExtrema.Monster.MONSTER_THEOREM_CERTIFICATE
#check @FactorExtrema.Monster.MONSTER_THEOREM
#check @FactorExtrema.Monster.CanonicalMonsterNormalFormData
#check @FactorExtrema.Monster.CanonicalMonsterNormalForm
#check @FactorExtrema.Monster.canonicalMonsterNormalFormData_of_certificate
#check @FactorExtrema.Monster.MONSTER_THEOREM_CANONICAL_NORMAL_FORM
#check @FactorExtrema.Monster.ExactCanonicalMonsterNormalFormData
#check @FactorExtrema.Monster.ExactCanonicalMonsterNormalForm
#check @FactorExtrema.Monster.exactCanonicalMonsterNormalFormData_of_canonical
#check @FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM
#check @FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT
#check @FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT
#check @FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_POINTWISE

#print axioms FactorExtrema.STRUCTURAL_FACTOR_EXTREMA
#print axioms FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
#print axioms FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
#print axioms FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
#print axioms FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
#print axioms FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
#print axioms FactorExtrema.Monster.primeList_prod_pos
#print axioms FactorExtrema.Monster.peelStep_next_lt_current_of_prime_factors
#print axioms FactorExtrema.Monster.peelStep_rank_drop_of_prime_factors
#print axioms FactorExtrema.Monster.wellFoundedMultiplicativeBVDescentWitness
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CERTIFICATE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
#print axioms FactorExtrema.Monster.canonicalMonsterNormalFormData_of_certificate
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CANONICAL_NORMAL_FORM
#print axioms FactorExtrema.Monster.exactCanonicalMonsterNormalFormData_of_canonical
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_POINTWISE
