import OddZetaConditional.Zeta3ExplicitRootCertificate
import OddZetaConditional.Zeta3BetaAdmission

/-!
# The actual order-five root supplies a factorial-six certificate

Six explicit integer coefficients certify the existing order-five root
through the finite annihilator API. The actual all-order enclosure and a
literal shifted check then exclude every rational denominator dividing
720. In particular this adds denominator 9 and denominator 16 to the
earlier divisor-120 exclusion. The scaled zeta value is in the open cell
(865,866).

The explicit data were prepared by exact rational arithmetic; every
assertion below has an ordinary Lean proof body. No native_decide, axiom,
cofinality input, or assumed zeta enclosure is used.

PREPARED_SOURCE: native acceptance of these new finite proof bodies is
unobserved. The imported analytic chain has its separately recorded pass.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3OrderFiveCertificate

open scoped BigOperators
open Zeta3ExplicitRootCertificate

def coefficientsFive : Fin 6 → ℤ :=
  ![-403151306884913922111001,
    27854514904167852443829000,
    -323282931754120093334187000,
    1263635936276731942746752000,
    -1943101040552306957892339000,
    1014179547047986254333763008]

def coefficientSumFive : ℤ := 38882874615574084375707007

def numeratorFive : ℤ := 1261192519455766544608793689103

def denominatorFive : ℕ := 1049837614620500278144089189000

/-- The six coefficients pass normalization, all five cube rows, and
the exact harmonic readout. These are finite scalar computations. -/
theorem integerCertificate_five :
    IntegerRootCertificate (n := 5) coefficientsFive coefficientSumFive
      ((numeratorFive : ℚ) / (denominatorFive : ℚ)) := by
  constructor
  · norm_num [coefficientSumFive]
  · norm_num [coefficientsFive, coefficientSumFive, Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [coefficientsFive, Fin.sum_univ_succ]
  · norm_num [coefficientsFive, coefficientSumFive, numeratorFive,
      denominatorFive, harmonic, Fin.sum_univ_succ, Finset.sum_range_succ]

/-- The rational readout is the unchanged actual determinant root. -/
theorem determinantRoot_five :
    determinantRoot 3 5 = (numeratorFive : ℚ) / (denominatorFive : ℚ) :=
  determinantRoot_eq integerCertificate_five

theorem determinantRoot_five_num_den :
    (determinantRoot 3 5).num = numeratorFive ∧
      (determinantRoot 3 5).den = denominatorFive := by
  simpa only [determinantRoot_five] using
    quotient_num_den numeratorFive denominatorFive (by decide) (by decide)

/-- A literal integer check, with no rational-number projections. -/
theorem literal_shiftedCheck :
    Zeta3RationalInterval.shiftedCheck 720 1764 900
      numeratorFive denominatorFive = true := by
  decide

/-- A passing instance of the existing actual-root checker. -/
theorem shiftedDeterminantCheck_six_five :
    Zeta3DualCertificate.shiftedDeterminantCheck 6 5 = true := by
  have hF : Nat.factorial 6 = 720 := by decide
  have hS : Zeta3DualCertificate.lowerDen 5 = 1764 := by
    norm_num [Zeta3DualCertificate.lowerDen]
  have hT : Zeta3DualCertificate.upperDen 5 = 900 := by
    norm_num [Zeta3DualCertificate.upperDen]
  simpa only [Zeta3DualCertificate.shiftedDeterminantCheck,
    Zeta3DualCertificate.root, determinantRoot_five_num_den.1,
    determinantRoot_five_num_den.2, hF, hS, hT] using literal_shiftedCheck

/-- The existing checker soundness now has a proved actual-root instance. -/
theorem zeta3_720_not_integer :
    ∀ z : ℤ, (720 : ℝ) * oddZeta 1 ≠ (z : ℝ) := by
  have hF : Nat.factorial 6 = 720 := by decide
  simpa only [hF, Nat.cast_ofNat] using
    Zeta3DualCertificate.shiftedDeterminantCheck_sound
      Zeta3BetaAdmission.strictDeterminantEnclosure 6 5 (by decide)
      shiftedDeterminantCheck_six_five

private theorem root_five_real :
    (determinantRoot 3 5 : ℝ) =
      (numeratorFive : ℝ) / (denominatorFive : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) determinantRoot_five
  push_cast at h
  exact h

private theorem orderFive_bounds :
    (numeratorFive : ℝ) / (denominatorFive : ℝ) + 1 / 1764 < oddZeta 1 ∧
      oddZeta 1 < (numeratorFive : ℝ) / (denominatorFive : ℝ) + 1 / 900 := by
  have h := Zeta3BetaAdmission.strictDeterminantEnclosure 5 (by decide)
  have hS : Zeta3DualCertificate.lowerDen 5 = 1764 := by
    norm_num [Zeta3DualCertificate.lowerDen]
  have hT : Zeta3DualCertificate.upperDen 5 = 900 := by
    norm_num [Zeta3DualCertificate.upperDen]
  simpa only [Zeta3DualCertificate.root, root_five_real, hS, hT,
    Nat.cast_ofNat] using h

/-- The cell endpoints are explicit; the inequalities use the actual
zeta value through the proved order-five enclosure. -/
theorem zeta3_720_cell :
    865 < (720 : ℝ) * oddZeta 1 ∧ (720 : ℝ) * oddZeta 1 < 866 := by
  constructor
  · calc
      (865 : ℝ) < (720 : ℝ) *
          ((numeratorFive : ℝ) / (denominatorFive : ℝ) + 1 / 1764) := by
        norm_num [numeratorFive, denominatorFive]
      _ < (720 : ℝ) * oddZeta 1 :=
        mul_lt_mul_of_pos_left orderFive_bounds.1 (by norm_num)
  · calc
      (720 : ℝ) * oddZeta 1 < (720 : ℝ) *
          ((numeratorFive : ℝ) / (denominatorFive : ℝ) + 1 / 900) :=
        mul_lt_mul_of_pos_left orderFive_bounds.2 (by norm_num)
      _ < 866 := by norm_num [numeratorFive, denominatorFive]

/-- A finite exclusion with no enclosure or cofinality argument supplied
by the caller. The only hypothesis is divisibility of q's denominator. -/
theorem ZETA3_FINITE_DIVISOR_720_EXCLUSION
    (q : ℚ) (hq : q.den ∣ 720) : oddZeta 1 ≠ (q : ℝ) := by
  obtain ⟨d, hd⟩ := hq
  have hdR : (720 : ℝ) = (q.den : ℝ) * (d : ℝ) := by
    exact_mod_cast hd
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hz : (720 : ℝ) * (q : ℝ) =
      ((q.num * (d : ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def, hdR]
    push_cast
    field_simp [hp.ne'] <;> ring
  intro he
  apply zeta3_720_not_integer (q.num * (d : ℤ))
  rw [he]
  exact hz

theorem zeta3_ne_rat_den_nine (q : ℚ) (hq : q.den = 9) :
    oddZeta 1 ≠ (q : ℝ) := by
  apply ZETA3_FINITE_DIVISOR_720_EXCLUSION q
  rw [hq]
  decide

theorem zeta3_ne_rat_den_sixteen (q : ℚ) (hq : q.den = 16) :
    oddZeta 1 ≠ (q : ℝ) := by
  apply ZETA3_FINITE_DIVISOR_720_EXCLUSION q
  rw [hq]
  decide

end AttackOnZeta.Zeta3OrderFiveCertificate
