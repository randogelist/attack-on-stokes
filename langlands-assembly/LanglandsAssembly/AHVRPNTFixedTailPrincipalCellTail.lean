import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalCellTail

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailPrincipalCellIdentity
open AHVRPNTFixedTailPrincipalCellBound

open Finset

/-!
# Uniform finite-tail bound for the principal-cell correction

The individual principal correction satisfies

  ||E_N|| <= b * N^(-b-3/2).

For b in [b0,b1], the finite sum from X to Y-1 is bounded by an antitone
p-series tail.  Starting at X >= 2, the sum-integral comparison and
X-1 >= (X+1)/3 absorb the full correction into the frozen tailRate.

This module is scalar and uniform in the height variable.
-/

def principalCellTailCoefficient (b0 b1 : ℝ) : ℝ :=
  b1 * (Real.rpow 3 (b0 / 2) / (b0 + 1 / 2))

theorem principalCellTailCoefficient_nonneg
    (b0 b1 : ℝ) (hb0 : 0 < b0) (hb01 : b0 ≤ b1) :
    0 ≤ principalCellTailCoefficient b0 b1 := by
  unfold principalCellTailCoefficient
  have hb1 : 0 ≤ b1 := le_trans hb0.le hb01
  have hd : 0 < b0 + 1 / 2 := by linarith
  positivity

theorem principalCellTerm_le_uniform
    (b0 b1 b : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (N : ℕ) (hN : 1 ≤ N) :
    b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) ≤
      b1 * Real.rpow (N : ℝ) (-b0 - (3 / 2 : ℝ)) := by
  have hb : 0 ≤ b := le_trans hb0.le hbL
  have hb1 : 0 ≤ b1 := le_trans hb0.le hb01
  have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp :
      -b - (3 / 2 : ℝ) ≤ -b0 - (3 / 2 : ℝ) := by
    linarith
  have hp :
      Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) ≤
        Real.rpow (N : ℝ) (-b0 - (3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  exact mul_le_mul hbR hp
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hb

/-- Antitone p-series finite tail compared with the improper integral starting
one integer earlier. -/
theorem rpow_sum_Ico_le_integral
    (r : ℝ) (hr : r < -1)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ N ∈ Ico X Y, Real.rpow (N : ℝ) r) ≤
      ∫ x in Ioi ((X - 1 : ℕ) : ℝ), Real.rpow x r := by
  let a : ℕ := X - 1
  let c : ℕ := Y - 1
  have ha0 : 0 < (a : ℝ) := by
    dsimp [a]
    exact_mod_cast (show 0 < X - 1 by omega)
  let f : ℝ → ℝ := fun x => Real.rpow x r
  have hanti : AntitoneOn f (Icc (a : ℝ) (c : ℝ)) := by
    intro x hx y hy hxy
    apply Real.rpow_le_rpow_of_nonpos
    · exact ha0.trans_le hx.1
    · exact hxy
    · linarith
  have hint : IntegrableOn f (Ioi (a : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hr ha0
  have hnonneg :
      ∀ x ∈ Ioi (a : ℝ), 0 ≤ f x := by
    intro x hx
    exact Real.rpow_nonneg hx.le _
  have hs :=
    hanti.sum_Ico_le_integral hint hnonneg
  dsimp [f] at hs
  have hshift :
      (∑ N ∈ Ico X Y, Real.rpow (N : ℝ) r) =
        ∑ N ∈ Ico a c,
          Real.rpow ((N + 1 : ℕ) : ℝ) r := by
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    apply sum_congr
    · congr
      omega
    · intro i hi
      congr 2
      dsimp [a]
      norm_cast
      omega
  rw [hshift]
  exact hs

/-- The improper p-series majorant is itself bounded by the frozen tailRate. -/
theorem rpow_integral_tail_le_tailRate
    (b0 : ℝ) (hb0 : 0 < b0)
    (X : ℕ) (hX : 2 ≤ X) :
    (∫ x in Ioi ((X - 1 : ℕ) : ℝ),
        Real.rpow x (-b0 - (3 / 2 : ℝ))) ≤
      (Real.rpow 3 (b0 / 2) / (b0 + 1 / 2)) *
        tailRate b0 X := by
  let a : ℝ := b0 / 2
  let d : ℝ := b0 + 1 / 2
  let z : ℝ := ((X - 1 : ℕ) : ℝ)
  let w : ℝ := ((X + 1 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hz : 0 < z := by
    dsimp [z]
    exact_mod_cast (show 0 < X - 1 by omega)
  have hw : 0 < w := by dsimp [w]; positivity
  have hr : -b0 - (3 / 2 : ℝ) < -1 := by linarith
  rw [integral_Ioi_rpow_of_lt hr hz]
  have hexp :
      -b0 - (3 / 2 : ℝ) + 1 = -d := by
    dsimp [d]
    ring
  rw [hexp]
  have hInt :
      -Real.rpow z (-d) / (-d) =
        Real.rpow z (-d) / d := by
    field_simp [hd.ne']
    ring
  rw [hInt]
  have hzw : w / 3 ≤ z := by
    dsimp [w, z]
    have hreal :
        (((X + 1 : ℕ) : ℝ) : ℝ) ≤
          3 * (((X - 1 : ℕ) : ℝ) : ℝ) := by
      exact_mod_cast (show X + 1 ≤ 3 * (X - 1) by omega)
    linarith
  have hw3 : 1 ≤ w / 3 := by
    dsimp [w]
    have : (3 : ℝ) ≤ ((X + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ X + 1 by omega)
    linarith
  have h1 :
      Real.rpow z (-d) ≤ Real.rpow (w / 3) (-d) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hzw (by linarith)
  have h2 :
      Real.rpow (w / 3) (-d) ≤
        Real.rpow (w / 3) (-a) :=
    Real.rpow_le_rpow_of_exponent_le hw3 (by
      dsimp [a, d]
      linarith)
  have hscale :
      Real.rpow (w / 3) (-a) =
        Real.rpow 3 a * Real.rpow w (-a) := by
    rw [Real.div_rpow (by positivity) (by norm_num),
      Real.rpow_neg hw.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [div_eq_mul_inv, inv_inv]
    ring
  have hpow :
      Real.rpow z (-d) ≤
        Real.rpow 3 a * Real.rpow w (-a) :=
    h1.trans (h2.trans_eq hscale)
  have hdiv :
      Real.rpow z (-d) / d ≤
        (Real.rpow 3 a * Real.rpow w (-a)) / d :=
    div_le_div_of_nonneg_right hpow hd.le
  calc
    Real.rpow z (-d) / d
        ≤ (Real.rpow 3 a * Real.rpow w (-a)) / d := hdiv
    _ = (Real.rpow 3 a / d) * Real.rpow w (-a) := by ring
    _ = (Real.rpow 3 (b0 / 2) / (b0 + 1 / 2)) *
          tailRate b0 X := by
      rfl

/-- Uniform finite scalar tail for all principal cell errors. -/
theorem PRINCIPAL_CELL_SCALAR_TAIL_LE_TAIL_RATE
    (b0 b1 b : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ N ∈ Ico X Y,
      b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ))) ≤
      principalCellTailCoefficient b0 b1 *
        tailRate b0 X := by
  have hterm :
      (∑ N ∈ Ico X Y,
        b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ))) ≤
      ∑ N ∈ Ico X Y,
        b1 * Real.rpow (N : ℝ) (-b0 - (3 / 2 : ℝ)) := by
    apply sum_le_sum
    intro N hN
    exact principalCellTerm_le_uniform
      b0 b1 b hb0 hb01 hbL hbR N
      (by
        have := (mem_Ico.mp hN).1
        omega)
  have hr : -b0 - (3 / 2 : ℝ) < -1 := by linarith
  have hsum :=
    rpow_sum_Ico_le_integral
      (-b0 - (3 / 2 : ℝ)) hr X Y hX hXY
  have hint :=
    rpow_integral_tail_le_tailRate b0 hb0 X hX
  have hb1 : 0 ≤ b1 := le_trans hb0.le hb01
  calc
    (∑ N ∈ Ico X Y,
      b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)))
        ≤ ∑ N ∈ Ico X Y,
          b1 * Real.rpow (N : ℝ) (-b0 - (3 / 2 : ℝ)) := hterm
    _ = b1 *
        (∑ N ∈ Ico X Y,
          Real.rpow (N : ℝ) (-b0 - (3 / 2 : ℝ))) := by
      rw [mul_sum]
    _ ≤ b1 *
        (∫ x in Ioi ((X - 1 : ℕ) : ℝ),
          Real.rpow x (-b0 - (3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum hb1
    _ ≤ b1 *
        ((Real.rpow 3 (b0 / 2) / (b0 + 1 / 2)) *
          tailRate b0 X) :=
      mul_le_mul_of_nonneg_left hint hb1
    _ = principalCellTailCoefficient b0 b1 *
        tailRate b0 X := by
      unfold principalCellTailCoefficient
      ring

end AHVRPNTFixedTailPrincipalCellTail
end LanglandsAssembly
