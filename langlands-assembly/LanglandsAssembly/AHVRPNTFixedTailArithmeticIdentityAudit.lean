import LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailArithmeticIdentityAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailArithmeticIdentity

/-!
# Corrected-prime increment identity audit

This layer is exact arithmetic bookkeeping. It contains no asymptotic estimate
for the principal cell error and therefore does not close FixedTailTarget.

The main audit checks that a fixed-response increment decomposes into the
power-weighted critical boundary increment plus the explicitly visible
principal-character cell discrepancy.
-/

example (b t : ℝ) :
    point b t = criticalPoint t + (b : ℂ) :=
  point_eq_criticalPoint_add b t

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) (N : ℕ) :
    LSeries.term (twistCoeff χ) (point b t) (N + 1) =
      (powerWeight b N : ℂ) *
        LSeries.term (twistCoeff χ) (criticalPoint t) (N + 1) :=
  term_point_eq_powerWeight_mul_critical χ b t N

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (s : ℂ) :
    primeSum χ (N + 1) s - primeSum χ N s =
      LSeries.term (twistCoeff χ) s (N + 1) :=
  primeSum_succ_sub χ N s

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    correctedIncrement χ N s =
      LSeries.term (twistCoeff χ) s (N + 1) -
        (if q = 1 then
          ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)
        else 0) :=
  correctedIncrement_eq_term_sub_cell χ N hN s

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    correctedIncrement χ N (point b t) =
      (powerWeight b N : ℂ) *
        correctedIncrement χ N (criticalPoint t) -
      (if q = 1 then principalCellError b t N else 0) :=
  correctedIncrement_point_eq_weighted_critical_sub_error χ b t N hN

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    fixedResponse χ (N + 1) b t - fixedResponse χ N b t =
      - powerWeight b N *
          (boundarySum χ (N + 1) t - boundarySum χ N t) +
        (if q = 1 then (principalCellError b t N).re else 0) :=
  FIXED_RESPONSE_INCREMENT_IDENTITY χ b t N hN

#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.point_eq_criticalPoint_add
#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.term_point_eq_powerWeight_mul_critical
#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.primeSum_succ_sub
#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.principalIntegral_succ_sub
#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.correctedIncrement_eq_term_sub_cell
#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.correctedIncrement_point_eq_weighted_critical_sub_error
#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.boundarySum_succ_sub
#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.fixedResponse_succ_sub
#print axioms LanglandsAssembly.AHVRPNTFixedTailArithmeticIdentity.FIXED_RESPONSE_INCREMENT_IDENTITY

end AHVRPNTFixedTailArithmeticIdentityAudit
end LanglandsAssembly
