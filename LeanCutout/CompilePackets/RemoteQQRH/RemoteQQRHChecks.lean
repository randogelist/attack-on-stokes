import QQRH
import RHMaster.AngularCoverage
import RHMaster.QQRHClosure
import Lean.Util.CollectAxioms

example : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    |s.im| < 13 * |s.re - 1 / 2| → riemannZeta s ≠ 0 :=
  RHMaster.QQRH_thirteen

example : RiemannHypothesis ↔
    ∀ r : ℝ, 255 / 7 < r → ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      x ≤ -(84 / 85 : ℝ) → 0 ≤ AngularRegularity.actualAngularSlope r x :=
  RHMaster.native_RH_iff_angularResidualNonnegative

example : RiemannHypothesis ↔ ∀ m : ℝ, 0 < m → QQRH m :=
  RHMaster.rh_iff_allSlopeQQRH

example : ∀ r : ℝ, 0 ≤ r → r ≤ 255 / 7 → ∀ x : ℝ,
    -1 ≤ x → x ≤ 1 → 0 < QQRH.profile r x :=
  QQRH.second_full_x_positive

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
    ``QQRH.two,
    ``QQRH.ten,
    ``QQRH.eleven,
    ``QQRH.of_sq_lt_122,
    ``QQRH.second_full_x_monotone,
    ``QQRH.second_full_x_range_anchor,
    ``QQRH.second_full_x_positive,
    ``RHMaster.QQRH_thirteen,
    ``RHMaster.actualAngularSlope_nonnegative_on_known_region,
    ``RHMaster.native_RH_of_angularResidualNonnegative,
    ``RHMaster.native_RH_iff_angularResidualNonnegative,
    ``RHMaster.rh_iff_allSlopeQQRH,
    ``RHMaster.rh_iff_cofinalSlopeQQRH] do
    let axioms ← collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "{decl} depends on an unexpected axiom: {axioms}"
    logInfo m!"{decl}: {axioms}"
