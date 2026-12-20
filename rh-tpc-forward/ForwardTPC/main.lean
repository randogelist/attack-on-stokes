import ForwardTPC.Spine.RankUpper
import ForwardTPC.Spine.LineInput
import ForwardTPC.Spine.CubeBound
import ForwardTPC.Spine.Distribution
import AttackOnTPC.RHTPC.Spine.SignedAbel

/-!
# Ordinary RH and the original mixed-sieve comparison imply ordinary TPC

The rank estimate needs an unspecified constant. The progression estimate
uses the native nonprincipal-character theorem, audited separately below.
An alternative receiver isolates the classical fixed-residue BV estimate.
-/

set_option autoImplicit false
namespace AttackOnTPC.RHTPC

theorem gap_of_cube_distribution (hb : CubeBV) : SmallMainGap :=
  smallMainGap_of_windows (abelWindows_of_signed (signedAbelTest_of_cubeBV hb))

theorem tpc_of_rh_and_bv (hb : FixedResidueBV) (cx : CX_RH_TPC_MIXED_SIEVE)
    (hrh : _root_.RiemannHypothesis) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_subquartic cx (subquartic_of_rh hrh)
    (gap_of_cube_distribution (cubeBV_of_fixedResidueBV hb))

theorem forward_cubeBV (hrh : _root_.RiemannHypothesis) : CubeBV :=
  cubeBV_of_line (primitiveLine_of_rh hrh)

theorem forward_twin_mass (cx : CX_RH_TPC_MIXED_SIEVE)
    (hrh : _root_.RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ ε * (X:ℝ) ≤ twinMass X :=
  cofinal_twin_mass cx (subquartic_of_rh hrh)
    (gap_of_cube_distribution (forward_cubeBV hrh))

theorem tpc_of_ordinary_rh (cx : CX_RH_TPC_MIXED_SIEVE)
    (hrh : _root_.RiemannHypothesis) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_twinMass_cofinal (forward_twin_mass cx hrh)

end AttackOnTPC.RHTPC

#print axioms RHNative.nonprincipal_zeros_on_line_fromCompact
#print axioms GlobalTheory.ExplicitFormula.truncated_explicit_formula
#print axioms RHRed.primeSum_upper_of_rh
#print axioms AttackOnTPC.RHTPC.upperIntegratedPsi_of_rh
#print axioms AttackOnTPC.RHTPC.subquartic_of_rh
#print axioms AttackOnTPC.RHTPC.primitiveLine_of_rh
#print axioms AttackOnTPC.RHTPC.uniform_mass
#print axioms AttackOnTPC.RHTPC.uniform_primitive
#print axioms AttackOnTPC.RHTPC.uniform_all_characters
#print axioms AttackOnTPC.RHTPC.uniform_psiRow
#print axioms AttackOnTPC.RHTPC.forward_cubeBV
#print axioms AttackOnTPC.RHTPC.tpc_of_rh_and_bv
#print axioms AttackOnTPC.RHTPC.forward_twin_mass
#print axioms AttackOnTPC.RHTPC.tpc_of_ordinary_rh
