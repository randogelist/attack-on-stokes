import AttackOnCollatz.Constructive27
import AttackOnCollatz.TwoAdicReturn27
import AttackOnCollatz.DyadicAffine27
import AttackOnCollatz.OddRunValuation
import AttackOnCollatz.AffineDefectValuation
import AttackOnCollatz.ReturnRuleDichotomy27
import AttackOnCollatz.DefectLexCertificate27
import AttackOnCollatz.LocalFirstReturn27

/-!
# Scoped constructive Collatz root

This root contains only the constructive `20 mod 27` spine and its verified
arithmetic/certificate providers. It intentionally excludes the independent
prime–integer total-variation aggregate, whose older modules have separate
open diagnostics.

The local first-return layer proves that every section excursion either reaches
`1` or returns, and therefore global capture is used only once before abstract
first-return well-foundedness closes the section. It does not prove either the
capture clauses or first-return well-foundedness.

Elaboration of this module is a scoped native work check, not an unconditional
Collatz proof or final certification.
-/

#check AttackOnCollatz.MONKS_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
#check AttackOnCollatz.MONKS_AND_RETURN_MEASURE_27_IMPLIES_COLLATZ
#check AttackOnCollatz.MONKS_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
#check AttackOnCollatz.MONKS_AND_FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
#check AttackOnCollatz.MONKS_AND_AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
#check AttackOnCollatz.MONKS_AND_TWO_ADIC_LEX_RETURN_27_IMPLIES_COLLATZ
#check AttackOnCollatz.MONKS_AND_DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
#check AttackOnCollatz.firstReturn27_has_dyadic_affine_rule
#check AttackOnCollatz.prefixRule_numeric_or_defect_descent
#check AttackOnCollatz.twentyModTwentySeven_reachesOne_or_returns
#check AttackOnCollatz.firstReturn27_of_bad_section
#check AttackOnCollatz.section_reachesOne_of_local_wellFoundedFirstReturn27
#check AttackOnCollatz.BAD_CAPTURE_AND_LOCAL_WELLFOUNDED_RETURN_27_IMPLIES_COLLATZ
#check AttackOnCollatz.MONKS_AND_LOCAL_WELLFOUNDED_RETURN_27_IMPLIES_COLLATZ
