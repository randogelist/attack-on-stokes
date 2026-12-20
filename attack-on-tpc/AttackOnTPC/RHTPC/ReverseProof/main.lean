import AttackOnTPC.RHTPC.ReverseProof.Spine.RemainderClosure
import AttackOnTPC.RHTPC.ReverseProof.Spine.AbelDifference
import AttackOnTPC.RHTPC.ReverseProof.Spine.MainDerivative
import AttackOnTPC.RHTPC.ReverseProof.Spine.PacketDerivative
import AttackOnTPC.RHTPC.ReverseProof.Spine.LogRemainder
import AttackOnTPC.RHTPC.ReverseProof.Spine.OddQuotient
import AttackOnTPC.RHTPC.ReverseProof.Spine.ParityKernel
import AttackOnTPC.RHTPC.ReverseProof.Spine.SmallCutoffs

/-!
# From analytical or arithmetic twin starts to RH

The first group of implications records the analytic interface. The
second group applies the proof of HolomorphicMellinRemainder. Ordinary
TPC, cofinal Q equalities and divergence of the parity mass are
interchangeable inputs. The arithmetic comparison remains explicit.
No proof of TPC or of the converse implication is claimed.
-/

set_option autoImplicit false
open Filter

namespace AttackOnTPC.RHTPC

theorem analytic_tpc_iff_Q : Tendsto parityMass atTop atTop ↔ CofinalQEquality :=
  parityMass_iff_tpc.trans tpc_iff_cofinalQ

theorem gp_tail_iff_Q : AttackOnTPC.GPTailFloor ↔ CofinalQEquality :=
  AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.symm.trans tpc_iff_cofinalQ

theorem rh_from_tpc (ha : HolomorphicMellinRemainder)
    (cx : CX_RH_TPC_MIXED_SIEVE) (ht : AttackOnTPC.TwinPrimeConjecture) :
    _root_.RiemannHypothesis :=
  rh_of_deficit (deficitTest_of_rates (mellinRates_of_remainder ha)) cx ht

theorem rh_from_Q (ha : HolomorphicMellinRemainder)
    (cx : CX_RH_TPC_MIXED_SIEVE) (hq : CofinalQEquality) :
    _root_.RiemannHypothesis :=
  rh_from_tpc ha cx (tpc_of_cofinalQ hq)

theorem rh_from_analytic_tpc (ha : HolomorphicMellinRemainder)
    (cx : CX_RH_TPC_MIXED_SIEVE) (ht : Tendsto parityMass atTop atTop) :
    _root_.RiemannHypothesis :=
  rh_from_Q ha cx (analytic_tpc_iff_Q.mp ht)

theorem rh_from_gp_tail (ha : HolomorphicMellinRemainder)
    (cx : CX_RH_TPC_MIXED_SIEVE) (ht : AttackOnTPC.GPTailFloor) :
    _root_.RiemannHypothesis :=
  rh_from_Q ha cx (gp_tail_iff_Q.mp ht)

/-- This version uses the literal logarithm of the quotient and the
factorial reference. Their finite parity identity is a separate input. -/
noncomputable def shiftedLogQ (n : ℕ) : ℝ :=
  Real.log (qNumerator n) - Real.log (qDenominator n)

noncomputable def factorialLogF (n : ℕ) : ℝ :=
  Real.log (Nat.factorial n) - 2 * Real.log (Nat.factorial (n/2))

theorem rh_from_log_ratio (ha : HolomorphicMellinRemainder)
    (cx : CX_RH_TPC_MIXED_SIEVE) (hid : LogParityIdentity factorialLogF shiftedLogQ)
    (ht : Tendsto (fun X => evenLogAverage shiftedLogQ X -
      evenLogAverage factorialLogF X) atTop atTop) : _root_.RiemannHypothesis :=
  rh_from_tpc ha cx ((logRatioAverage_iff_tpc hid).mp ht)

theorem rh_from_average (ha : HolomorphicMellinRemainder)
    (cx : CX_RH_TPC_MIXED_SIEVE) (hid : LogParityIdentity factorialLogF shiftedLogQ)
    (hb : StirlingBaseline factorialLogF)
    (ht : Tendsto (evenLogAverage shiftedLogQ) atTop atTop) :
    _root_.RiemannHypothesis :=
  rh_from_tpc ha cx ((evenLogAverage_iff_tpc hid hb).mp ht)

/-- The arithmetic inequality need only hold at cofinally many twin starts. -/
theorem rh_from_joint_cutoffs (ha : HolomorphicMellinRemainder)
    (hj : CofinalMixedTwins) : _root_.RiemannHypothesis :=
  rh_of_cofinal_mixed (deficitTest_of_rates (mellinRates_of_remainder ha)) hj

/-- This separate criterion imposes no primality condition on the cutoffs. -/
theorem rh_from_fourth_bound (ha : HolomorphicMellinRemainder)
    (hb : CofinalFourthBound) : _root_.RiemannHypothesis :=
  rh_of_cofinal_fourth (mellinRates_of_remainder ha) hb

/-- The arithmetic comparison and ordinary TPC suffice. -/
theorem rh_of_ordinary_tpc (cx : CX_RH_TPC_MIXED_SIEVE)
    (ht : AttackOnTPC.TwinPrimeConjecture) : _root_.RiemannHypothesis :=
  rh_from_tpc holomorphicMellinRemainder cx ht

theorem rh_of_Q_equalities (cx : CX_RH_TPC_MIXED_SIEVE)
    (hq : CofinalQEquality) : _root_.RiemannHypothesis :=
  rh_of_ordinary_tpc cx (tpc_of_cofinalQ hq)

theorem rh_of_analytic_tpc (cx : CX_RH_TPC_MIXED_SIEVE)
    (ht : Tendsto parityMass atTop atTop) : _root_.RiemannHypothesis :=
  rh_of_Q_equalities cx (analytic_tpc_iff_Q.mp ht)

theorem rh_of_gp_tail_floor (cx : CX_RH_TPC_MIXED_SIEVE)
    (ht : AttackOnTPC.GPTailFloor) : _root_.RiemannHypothesis :=
  rh_of_Q_equalities cx (gp_tail_iff_Q.mp ht)

theorem rh_of_joint_cutoffs (hj : CofinalMixedTwins) : _root_.RiemannHypothesis :=
  rh_from_joint_cutoffs holomorphicMellinRemainder hj

theorem rh_of_fourth_bound (hb : CofinalFourthBound) : _root_.RiemannHypothesis :=
  rh_from_fourth_bound holomorphicMellinRemainder hb

end AttackOnTPC.RHTPC

#print axioms AttackOnTPC.RHTPC.analytic_tpc_iff_Q
#print axioms AttackOnTPC.RHTPC.tpc_iff_cofinalQ
#print axioms AttackOnTPC.RHTPC.holomorphicMellinRemainder
#print axioms AttackOnTPC.RHTPC.reverse_mellinRates
#print axioms AttackOnTPC.RHTPC.rh_of_ordinary_tpc
#print axioms AttackOnTPC.RHTPC.rh_of_Q_equalities
#print axioms AttackOnTPC.RHTPC.rh_of_analytic_tpc
#print axioms AttackOnTPC.RHTPC.rh_of_gp_tail_floor
#print axioms AttackOnTPC.RHTPC.rh_of_joint_cutoffs
#print axioms AttackOnTPC.RHTPC.rh_of_fourth_bound
