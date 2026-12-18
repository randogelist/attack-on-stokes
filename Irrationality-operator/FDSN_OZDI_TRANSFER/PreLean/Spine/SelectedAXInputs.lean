import FDSN_OZDI_TRANSFER.PreLean.main
import Mathlib

/-!
# Selected arithmetic AX inputs for the OZDI PreLean target

Prepared from the user's uploaded master.txt register.

Selection policy:
* A39-A42 and A46 are copied as finite-slope QQRH inputs.
* A16 is copied as the von-Mangoldt divisor identity.
* Classical RH is a separate explicit CX input; A05 is an equivalence
  criterion and is not, by itself, an inhabitant of RH.
* A06/A10/A11 are to be consumed from the FDSP2 source theorem package,
  not duplicated as axioms here.
* Principal AHVR is an existing theorem (AHVR.principal_character_ahvr),
  not a new axiom. Its source import is kept separate until the AHVR
  library package is attached to this Lake target.

These declarations are opt-in. They are not imported by PreLean/main.lean,
and they do not prove RH, cofinal QQRH, P-admission, or OZDI.
-/ 

set_option autoImplicit false
noncomputable section

namespace FDSNOZDITransfer.PreLean.SelectedAX

open Set

/-- Literal zero-free wedge used by the master AX register's QQRH entries. -/
def QQRHAt (m : ℝ) : Prop :=
  ∀ s : ℂ,
    0 < s.re →
    s.re < 1 →
    |s.im| < m * |s.re - (1 : ℝ) / 2| →
    riemannZeta s ≠ 0

/-- AX39: zero exclusion at slope 2. -/
axiom ax39_qqrh_two : QQRHAt 2

/-- AX40: zero exclusion at slope 10. -/
axiom ax40_qqrh_ten : QQRHAt 10

/-- AX41: zero exclusion at slope 11. -/
axiom ax41_qqrh_eleven : QQRHAt 11

/-- AX42: bounded slope coverage from the master register. -/
axiom ax42_qqrh_of_sq_lt_122 {m : ℝ}
    (hm : 1 ≤ m) (hcap : m ^ 2 < 122) : QQRHAt m

/-- AX46 uses the distinct AngularMaster.QQRH predicate. Its current
source definition has the same displayed wedge, but we retain a separate
type until the donor module is imported. -/
def AngularMasterQQRHAt (m : ℝ) : Prop :=
  ∀ s : ℂ,
    0 < s.re →
    s.re < 1 →
    |s.im| < m * |s.re - (1 : ℝ) / 2| →
    riemannZeta s ≠ 0

/-- AX46: AngularMaster zero exclusion at slope 13. -/
axiom ax46_angularMaster_qqrh_thirteen : AngularMasterQQRHAt 13

/-- Cofinal QQRH is a separate, explicitly authorized input; it is not
inferred from the finite slope entries below. -/
def CofinalQQRH : Prop :=
  ∀ M : ℝ, 0 < M → ∃ m : ℝ, M ≤ m ∧ QQRHAt m

/-- Additional user-authorized CX/AX input: cofinal existence of QQRH
slopes. This is stronger than the finite A39-A42/A46 entries and is
kept as a separate named assumption rather than derived from them. -/
axiom ax_cofinal_qqrh : CofinalQQRH

/-- A chosen cofinal slope sequence, with its QQRH certificate at every
index. This is derived from the explicit cofinal input by classical choice. -/
noncomputable def cofinalQQRHSlope (n : ℕ) : ℝ :=
  Classical.choose
    (ax_cofinal_qqrh ((n : ℝ) + 1) (by positivity))

theorem cofinalQQRHSlope_spec (n : ℕ) :
    (n : ℝ) + 1 ≤ cofinalQQRHSlope n ∧
      QQRHAt (cofinalQQRHSlope n) :=
  Classical.choose_spec
    (ax_cofinal_qqrh ((n : ℝ) + 1) (by positivity))

/-- Separate standing CX input requested for the analytical branch.
This is not AX05: AX05 is an RH/theta-zero equivalence, not RH itself. -/
axiom cx_classicalRH : _root_.RiemannHypothesis

/-- AX16: von-Mangoldt divisor identity from the master register. -/
axiom ax16_mangoldt_mul_zeta_apply (n : ℕ) :
    (ArithmeticFunction.vonMangoldt *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d


/-- The finite AX support used alongside the two principal inputs:
A39-A42, A46 and A16 from the uploaded master register. -/
def FiniteArithmeticAX : Prop :=
  QQRHAt 2 ∧
  QQRHAt 10 ∧
  QQRHAt 11 ∧
  (∀ {m : ℝ}, 1 ≤ m → m ^ 2 < 122 → QQRHAt m) ∧
  AngularMasterQQRHAt 13 ∧
  (∀ n : ℕ,
    (ArithmeticFunction.vonMangoldt *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d)

/-- The selected finite AX inputs, kept separate from RH and cofinality. -/
theorem finiteArithmeticAX_available : FiniteArithmeticAX :=
  ⟨ax39_qqrh_two,
    ax40_qqrh_ten,
    ax41_qqrh_eleven,
    @ax42_qqrh_of_sq_lt_122,
    ax46_angularMaster_qqrh_thirteen,
    ax16_mangoldt_mul_zeta_apply⟩

/-- Explicit bundle of the selected inputs. The fields remain separately
named so #print axioms can expose their exact dependency. -/
structure Inputs where
  classicalRH : _root_.RiemannHypothesis
  qqrhTwo : QQRHAt 2
  qqrhTen : QQRHAt 10
  qqrhEleven : QQRHAt 11
  qqrhBounded : ∀ {m : ℝ}, 1 ≤ m → m ^ 2 < 122 → QQRHAt m
  cofinalQQRH : CofinalQQRH
  angularMasterQQRHThirteen : AngularMasterQQRHAt 13
  mangoldtDivisor : ∀ n : ℕ,
    (ArithmeticFunction.vonMangoldt *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d

/-- The selected AX/CX package, with no cofinality or P-admission hidden. -/
def selected : Inputs where
  classicalRH := cx_classicalRH
  qqrhTwo := ax39_qqrh_two
  qqrhTen := ax40_qqrh_ten
  qqrhEleven := ax41_qqrh_eleven
  qqrhBounded := @ax42_qqrh_of_sq_lt_122
  cofinalQQRH := ax_cofinal_qqrh
  angularMasterQQRHThirteen := ax46_angularMaster_qqrh_thirteen
  mangoldtDivisor := ax16_mangoldt_mul_zeta_apply

end FDSNOZDITransfer.PreLean.SelectedAX
