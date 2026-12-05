import LanglandsAssembly.AHVRPNTFixedTailBoundaryDecay

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryTailRate

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryDecay

/-!
# Uniform tail-rate bound for the AHVRPNT boundary Abel block

Set a=b0/2.  For b in the compact interval [b0,b1], the Abel coefficient is
uniformly bounded and the start power

  (X+1)^(a-b)

is bounded by the frozen tailRate

  (X+1)^(-b0/2).

Thus the full critical-boundary contribution to the fixed-abscissa tail has
the exact rate required by FixedAbscissaTailControl.
-/

def uniformBoundaryAbelCoefficient (b0 b1 : ℝ) : ℝ :=
  Real.rpow 2 (b0 / 2) + 2 +
    Real.rpow 2 (b0 / 2) * (b1 / (b0 / 2))

theorem uniformBoundaryAbelCoefficient_nonneg
    (b0 b1 : ℝ) (hb0 : 0 < b0) (hb01 : b0 ≤ b1) :
    0 ≤ uniformBoundaryAbelCoefficient b0 b1 := by
  unfold uniformBoundaryAbelCoefficient
  have ha : 0 < b0 / 2 := by linarith
  have hb1 : 0 ≤ b1 := le_trans hb0.le hb01
  positivity

theorem boundaryAbelCoefficient_le_uniform
    (b0 b1 b : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1) :
    boundaryAbelCoefficient (b0 / 2) b ≤
      uniformBoundaryAbelCoefficient b0 b1 := by
  let a : ℝ := b0 / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 ≤ b := le_trans hb0.le hbL
  have hb1 : 0 ≤ b1 := le_trans hb0.le hb01
  have hden : 0 < b - a := by dsimp [a]; linarith
  have haden : a ≤ b - a := by dsimp [a]; linarith
  have hratio : b / (b - a) ≤ b1 / a :=
    div_le_div₀ hb hbR ha haden
  have hpow : 0 ≤ Real.rpow 2 a := Real.rpow_nonneg (by norm_num) _
  have hmul :
      Real.rpow 2 a * (b / (b - a)) ≤
        Real.rpow 2 a * (b1 / a) :=
    mul_le_mul_of_nonneg_left hratio hpow
  unfold boundaryAbelCoefficient uniformBoundaryAbelCoefficient
  dsimp [a] at hmul ⊢
  unfold fixedTailCoefficient
  calc
    Real.rpow 2 (b0 / 2) + 2 +
        (Real.rpow 2 (b0 / 2) * b / (b - b0 / 2))
        =
      Real.rpow 2 (b0 / 2) + 2 +
        Real.rpow 2 (b0 / 2) * (b / (b - b0 / 2)) := by ring
    _ ≤
      Real.rpow 2 (b0 / 2) + 2 +
        Real.rpow 2 (b0 / 2) * (b1 / (b0 / 2)) :=
      add_le_add_left hmul _
    _ = _ := rfl

/-- Uniform compact-abscissa tail-rate bound for the actual boundary L1 block. -/
theorem BOUNDARY_ABEL_BLOCK_NORM_LE_TAIL_RATE
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 b1 C : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T (b0 / 2) X ≤ C)
    (X Y : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (b : ℝ) (hbL : b0 ≤ b) (hbR : b ≤ b1) :
    ‖boundaryAbelBlock χ T b (X - 1) (Y - X)‖ ≤
      C * uniformBoundaryAbelCoefficient b0 b1 *
        tailRate b0 X := by
  let a : ℝ := b0 / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 < b := lt_of_lt_of_le hb0 hbL
  have hab : a < b := by dsimp [a]; linarith
  have hbase :=
    BOUNDARY_ABEL_BLOCK_NORM_LE_START_POWER
      χ T a b C ha hb hab hC hscaled (X - 1) (Y - X)
  have hcoef :=
    boundaryAbelCoefficient_le_uniform b0 b1 b hb0 hb01 hbL hbR
  have hu :=
    uniformBoundaryAbelCoefficient_nonneg b0 b1 hb0 hb01
  have hnat : X - 1 + 2 = X + 1 := by omega
  have hxreal : (1 : ℝ) ≤ ((X + 1 : ℕ) : ℝ) := by positivity
  have hpow :=
    FIXED_TAIL_START_POWER_LE_TARGET
      b0 b (((X + 1 : ℕ) : ℝ)) hb0 hbL hxreal
  have hstart :
      Real.rpow (((X - 1) + 2 : ℕ) : ℝ) (a - b) ≤
        Real.rpow ((X + 1 : ℕ) : ℝ) (-(b0 / 2)) := by
    rw [hnat]
    simpa [a] using hpow
  calc
    ‖boundaryAbelBlock χ T b (X - 1) (Y - X)‖
        ≤ C * boundaryAbelCoefficient a b *
          Real.rpow (((X - 1) + 2 : ℕ) : ℝ) (a - b) := hbase
    _ ≤ C * uniformBoundaryAbelCoefficient b0 b1 *
          Real.rpow (((X - 1) + 2 : ℕ) : ℝ) (a - b) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef hC)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ C * uniformBoundaryAbelCoefficient b0 b1 *
          Real.rpow ((X + 1 : ℕ) : ℝ) (-(b0 / 2)) := by
      exact mul_le_mul_of_nonneg_left hstart
        (mul_nonneg hC hu)
    _ = C * uniformBoundaryAbelCoefficient b0 b1 *
          tailRate b0 X := by
      rfl

end AHVRPNTFixedTailBoundaryTailRate
end LanglandsAssembly
