import Statements
import New.Data.AdmissibleData
import New.Endgame.OneSidedCriterion

/-!
CX₁ is an explicit hypothesis. This file imports the one-sided criterion
and parameter data. It does not import New.Main or use New.grh.
Adapted change of level and reflection from the compact-4330 New/Main.lean
lines 174–196, Levent Alpöge with Claude, Apache-2.0. See NOTICE.
-/

set_option autoImplicit false
noncomputable section
namespace URHCXSpine
open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

/-- Mathematical content used from the generalized certificate, at all
admissible parameters. The eventual threshold can depend on P and ε. -/
def CX_ARITHMETIC_CI_RUN : Prop :=
  ∀ (P : Parameters) {ε : ℝ}, 0 < ε / 6 ∧ ε < 1 / 100 →
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)

abbrev CX_1 : Prop := CX_ARITHMETIC_CI_RUN

/-- Parameterized version of the change-of-level argument in the compact
New/Main.lean, lines 174–190 (Levent Alpöge with Claude, Apache-2.0).
The bound is supplied by the caller at the chosen parameters. -/
theorem right_of_CX_1 (base : CX_1) : DirichletLNonvanishingRightOfHalf := by
  intro q inst χ s right regular hz
  have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) s = 0 := by
    rw [entireL]
    grind [LFunction_changeLevel, changeLevel_eq_one_iff]
  set ε := (s.re ⊓ 1 - 2⁻¹) / 51
  have unit : IsUnit (9240 * q - 1 : ZMod (18480 * q)) :=
    .of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)])
  refine entireL_ne_zero_of_primeError_le (β := 8 * ε + 2⁻¹) (by grind)
    unit (fun d hd => ?_) s (by grind) _ induced
  let P := Parameters.mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, hd]
    norm_cast
    simp [↓natCast_eq_zero_iff, ← mul_assoc, mul_dvd_mul_iff_right])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    base P (by grind)⟩

theorem dirichlet_of_CX_1 (base : CX_1) : DirichletLZerosOnLine :=
  by
    have h := right_of_CX_1 base
    exact fun N _ ↦ by
      grind [h N, Complex.one_re, Complex.sub_re, → LFunction_one_sub_eq_zero,
        Complex.ext_iff, DirichletCharacter.gammaFactor, Complex.Gammaℝ_ne_zero_of_re_pos]

end URHCXSpine
end
