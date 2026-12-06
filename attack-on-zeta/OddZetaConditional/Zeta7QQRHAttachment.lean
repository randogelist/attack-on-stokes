import OddZetaConditional.UniformAdjacentQQRHObstruction
import OddZetaConditional.Zeta7UniformGramAttachment

/-!
# Actual seventh-zeta arithmetic slopes and native QQRH sampling

PREPARED_SOURCE: static inspection only; this module has not been executed.
The exact seventh-zeta providers were read at attack-on-stokes commit
de8442bbac502ec146b73e3309c649074ebcdbeb.
The new obstruction interface was prepared against
851a9a5264005b431043239723190961739663a4.

The actual Euler--Hankel roots supply positive arithmetic costs. QQRH at
their associated slopes remains an explicit hypothesis. The conjunction
theorem does not claim that arithmetic admission implies native QQRH, or
that native QQRH implies arithmetic admission. No endpoint axiom is used.
The exact cost-cone, integer-cone, and angular-defect equivalences require
no arithmetic admission premise.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.Zeta7QQRHAttachment

open Zeta7EulerHankel Zeta7UniformGramAttachment
open UniformAdjacentQQRHAttachment
open UniformAdjacentQQRHObstruction

theorem ZETA7_ARITHMETIC_COST_POS (J n : ℕ) :
    0 < UniformAdjacentSaturation.cost hankelRoot J n :=
  UniformAdjacentSaturation.cost_pos (oddZeta 3) hankelRoot
    ZETA7_POSITIVE_ERRORS ZETA7_HALF_CONTRACTION J n

theorem ZETA7_ADJACENT_ADMISSION_IFF_COFINAL_ARITHMETIC_SLOPES :
    Zeta7EulerAdjacent.AdjacentAdmission ↔ CofinalArithmeticSlopes hankelRoot :=
  adjacentAdmission_iff_generic.trans
    (ADJACENT_ADMISSION_IFF_COFINAL_ARITHMETIC_SLOPES
      hankelRoot ZETA7_ARITHMETIC_COST_POS)

theorem ZETA7_NATIVE_QQRH_CUTOFF (J n : ℕ) :
    LanglandsAssembly.slopeCutoff (arithmeticSlope hankelRoot J n) =
      1 - 2 * (UniformAdjacentSaturation.score hankelRoot J n : ℝ) :=
  native_slopeCutoff_arithmeticSlope hankelRoot J n
    (ZETA7_ARITHMETIC_COST_POS J n)

theorem ZETA7_NATIVE_QQRH_IFF_ZERO_COST_CONE (J n : ℕ) :
    LanglandsAssembly.QQRH (arithmeticSlope hankelRoot J n) ↔
      NativeZeroCostCone (UniformAdjacentSaturation.cost hankelRoot J n : ℝ) :=
  NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_COST_CONE
    hankelRoot J n (ZETA7_ARITHMETIC_COST_POS J n)

theorem ZETA7_NATIVE_QQRH_IFF_ZERO_INTEGER_CONE (J n : ℕ) :
    LanglandsAssembly.QQRH (arithmeticSlope hankelRoot J n) ↔
      NativeZeroIntegerCone hankelRoot J n :=
  NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_INTEGER_CONE
    hankelRoot J n (ZETA7_ARITHMETIC_COST_POS J n)

theorem ZETA7_NATIVE_QQRH_IFF_ZERO_ANGULAR_DEFECT_BOUND (J n : ℕ) :
    LanglandsAssembly.QQRH (arithmeticSlope hankelRoot J n) ↔
      NativeZeroAngularDefectBound (arithmeticDefect hankelRoot J n : ℝ) :=
  NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_ANGULAR_DEFECT_BOUND
    hankelRoot J n (ZETA7_ARITHMETIC_COST_POS J n)

/-- This exact all-zero comparison does not assume seventh-zeta admission. -/
theorem ZETA7_ALL_ARITHMETIC_QQRH_IFF_ALL_ZERO_ANGULAR_DEFECT_BOUNDS :
    NativeQQRHOnArithmeticSlopes hankelRoot ↔
      ∀ rho : ℂ, 0 < rho.re → rho.re < 1 → riemannZeta rho = 0 →
        ∀ J n : ℕ, zeroAngularDefect rho ≤ (arithmeticDefect hankelRoot J n : ℝ) :=
  ALL_ARITHMETIC_QQRH_IFF_ALL_ZERO_ANGULAR_DEFECT_BOUNDS
    hankelRoot ZETA7_ARITHMETIC_COST_POS

theorem ZETA7_ALL_ARITHMETIC_QQRH_IFF_ALL_ZERO_INTEGER_CONES :
    NativeQQRHOnArithmeticSlopes hankelRoot ↔
      ∀ J n : ℕ, NativeZeroIntegerCone hankelRoot J n :=
  ALL_ARITHMETIC_QQRH_IFF_ALL_ZERO_INTEGER_CONES
    hankelRoot ZETA7_ARITHMETIC_COST_POS

theorem ZETA7_QQRH_CERTIFIED_ADMISSION_IFF :
    QQRHCertifiedAdmission hankelRoot ↔
      Zeta7EulerAdjacent.AdjacentAdmission ∧ LanglandsAssembly.AllSlopeQQRH := by
  rw [adjacentAdmission_iff_generic]
  exact QQRH_CERTIFIED_ADMISSION_IFF_ADMISSION_AND_ALL_SLOPE_QQRH
    hankelRoot ZETA7_ARITHMETIC_COST_POS

theorem ZETA7_NATIVE_QQRH_SAMPLING_IFF_ALL_SLOPE_QQRH
    (ha : Zeta7EulerAdjacent.AdjacentAdmission) :
    NativeQQRHOnArithmeticSlopes hankelRoot ↔ LanglandsAssembly.AllSlopeQQRH :=
  NATIVE_QQRH_ON_ARITHMETIC_SLOPES_IFF_ALL_SLOPE_QQRH
    hankelRoot ZETA7_ARITHMETIC_COST_POS (adjacentAdmission_iff_generic.mp ha)

theorem ZETA7_IRRATIONAL_AND_ALL_SLOPE_QQRH_OF_CERTIFIED_ADMISSION
    (h : QQRHCertifiedAdmission hankelRoot) :
    Irrational (oddZeta 3) ∧ LanglandsAssembly.AllSlopeQQRH :=
  irrational_and_allSlopeQQRH_of_qqrhCertifiedAdmission
    (oddZeta 3) hankelRoot ZETA7_POSITIVE_ERRORS ZETA7_HALF_CONTRACTION h

end AttackOnZeta.Zeta7QQRHAttachment
