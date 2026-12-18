import FDSN_OZDI_TRANSFER.PreLean.main
import Mathlib
import QQRH
import RHMaster.QQRHClosure
import RHMaster.AngularCoverage

/-!
# Selected arithmetic AX inputs for the OZDI PreLean target

The finite-slope entries A39-A42 and A46 are imported as proved
RemoteQQRH source theorems. Cofinal QQRH is not a second CX: the pinned
source proves RH iff cofinal-slope QQRH. The divisor identity A16 is
also a Mathlib theorem.

The only standing conjectural input in this selection is classical RH.
No P-admission or OZDI statement is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace FDSNOZDITransfer.PreLean.SelectedAX

open Set

/-- The selected wedge predicate is definitionally the canonical
AngularMaster QQRH predicate from the pinned source package. -/
abbrev QQRHAt (m : ℝ) : Prop := AngularMaster.QQRH m

/-- AX39: slope-two zero exclusion, imported as a theorem. -/
theorem ax39_qqrh_two : QQRHAt 2 := QQRH.two

/-- AX40: slope-ten zero exclusion, imported as a theorem. -/
theorem ax40_qqrh_ten : QQRHAt 10 := QQRH.ten

/-- AX41: slope-eleven zero exclusion, imported as a theorem. -/
theorem ax41_qqrh_eleven : QQRHAt 11 := QQRH.eleven

/-- AX42: bounded slope coverage, imported as a theorem. -/
theorem ax42_qqrh_of_sq_lt_122 {m : ℝ}
    (hm : 1 ≤ m) (hcap : m ^ 2 < 122) : QQRHAt m :=
  QQRH.of_sq_lt_122 hm hcap

/-- AX46: slope-thirteen zero exclusion, imported as a theorem. -/
theorem ax46_angularMaster_qqrh_thirteen : QQRHAt 13 :=
  RHMaster.QQRH_thirteen

/-- Cofinal slope exclusion, using the exact pinned RHMaster predicate. -/
abbrev CofinalQQRH : Prop := RHMaster.CofinalSlopeQQRH

/-- The source theorem identifies classical RH with cofinal QQRH. -/
theorem classicalRH_iff_cofinalQQRH :
    _root_.RiemannHypothesis ↔ CofinalQQRH :=
  RHMaster.rh_iff_cofinalSlopeQQRH

/-- Cofinal QQRH is derived from the standing classical RH input;
it is not introduced as an independent axiom. -/
theorem cofinalQQRH_of_RH
    (hRH : _root_.RiemannHypothesis) : CofinalQQRH :=
  classicalRH_iff_cofinalQQRH.mp hRH

/-- Separate standing CX input: literal Mathlib classical RH. -/
axiom cx_classicalRH : _root_.RiemannHypothesis

/-- A selected unbounded slope sequence, now derived from RH through
the RH iff cofinal-QQRH theorem. -/
noncomputable def cofinalQQRHSlope (n : ℕ) : ℝ :=
  Classical.choose
    (cofinalQQRH_of_RH cx_classicalRH ((n : ℝ) + 1) (by positivity))

theorem cofinalQQRHSlope_spec (n : ℕ) :
    (n : ℝ) + 1 ≤ cofinalQQRHSlope n ∧
      QQRHAt (cofinalQQRHSlope n) :=
  Classical.choose_spec
    (cofinalQQRH_of_RH cx_classicalRH ((n : ℝ) + 1) (by positivity))

/-- A16: von-Mangoldt divisor identity, derived from the Mathlib
von-Mangoldt convolution identity and divisor-sum identity. -/
theorem ax16_mangoldt_mul_zeta_apply (n : ℕ) :
    (ArithmeticFunction.vonMangoldt *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
  rw [ArithmeticFunction.vonMangoldt_mul_zeta,
    ArithmeticFunction.vonMangoldt_sum]

/-- The finite AX support A39-A42, A46 and A16. All are theorem
instances from the pinned source or Mathlib, not fresh axioms. -/
def FiniteArithmeticAX : Prop :=
  QQRHAt 2 ∧
  QQRHAt 10 ∧
  QQRHAt 11 ∧
  (∀ {m : ℝ}, 1 ≤ m → m ^ 2 < 122 → QQRHAt m) ∧
  QQRHAt 13 ∧
  (∀ n : ℕ,
    (ArithmeticFunction.vonMangoldt *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d)

/-- All finite arithmetic AX entries are available without new
arithmetic assumptions. -/
theorem finiteArithmeticAX_available : FiniteArithmeticAX :=
  ⟨ax39_qqrh_two,
    ax40_qqrh_ten,
    ax41_qqrh_eleven,
    @ax42_qqrh_of_sq_lt_122,
    ax46_angularMaster_qqrh_thirteen,
    ax16_mangoldt_mul_zeta_apply⟩

/-- Explicit selected input bundle. Cofinal QQRH is stored as a derived
field for convenient downstream use, but is obtained from classical RH. -/
structure Inputs where
  classicalRH : _root_.RiemannHypothesis
  qqrhTwo : QQRHAt 2
  qqrhTen : QQRHAt 10
  qqrhEleven : QQRHAt 11
  qqrhBounded : ∀ {m : ℝ}, 1 ≤ m → m ^ 2 < 122 → QQRHAt m
  cofinalQQRH : CofinalQQRH
  angularMasterQQRHThirteen : QQRHAt 13
  mangoldtDivisor : ∀ n : ℕ,
    (ArithmeticFunction.vonMangoldt *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d

/-- Selected package: only classical RH is a standing CX here. -/
def selected : Inputs where
  classicalRH := cx_classicalRH
  qqrhTwo := ax39_qqrh_two
  qqrhTen := ax40_qqrh_ten
  qqrhEleven := ax41_qqrh_eleven
  qqrhBounded := @ax42_qqrh_of_sq_lt_122
  cofinalQQRH := cofinalQQRH_of_RH cx_classicalRH
  angularMasterQQRHThirteen := ax46_angularMaster_qqrh_thirteen
  mangoldtDivisor := ax16_mangoldt_mul_zeta_apply

#check classicalRH_iff_cofinalQQRH
#check cofinalQQRHSlope_spec
#check finiteArithmeticAX_available
#print axioms classicalRH_iff_cofinalQQRH
#print axioms finiteArithmeticAX_available

end FDSNOZDITransfer.PreLean.SelectedAX
