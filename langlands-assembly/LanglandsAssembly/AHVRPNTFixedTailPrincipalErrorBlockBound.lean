import LanglandsAssembly.AHVRPNTFixedTailL1BlockIdentity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalErrorBlockBound

open Finset
open AHVRPNTSharpCutoff
open AHVRPNTFixedTailPrincipalErrorL1
open AHVRPNTFixedTailL1BlockIdentity

/-!
# Principal-error block bound

The principal remainder has the pointwise one-cell estimate

  ||E_n||_L1 <= 2 T b (n+1)^(-b-3/2).

The finite scalar tail is bounded by the first term plus the improper integral
from m+1, hence

  sum_{i<N} (m+i+1)^(-b-3/2)
    <= 3 (m+1)^(-b-1/2).

For b in [b0,b1], the exponent is stronger than -b0/2.  The shift from m+1
to the frozen tail-rate base m+2 costs only 2^(b0/2).  Thus the whole principal
error block has the same frozen tail rate as the boundary block.

No arithmetic hypothesis occurs in this module.
-/

private theorem shifted_rpow_tail_integrable
    (b : ℝ) (hb : 0 < b) (x : ℝ) (hx : 0 < x) :
    IntegrableOn
      (fun u : ℝ => u ^ (-b - (3 / 2 : ℝ)))
      (Ioi x) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) hx

private theorem shifted_rpow_tail_antitone
    (b : ℝ) (hb : 0 < b) :
    AntitoneOn
      (fun u : ℝ => u ^ (-b - (3 / 2 : ℝ)))
      (Ioi 0) :=
  (Real.strictAntiOn_rpow_Ioi_of_exponent_neg
    (by linarith : -b - (3 / 2 : ℝ) < 0)).antitoneOn

/-- Finite shifted p-series tail. -/
theorem PRINCIPAL_RPOW_BLOCK_SUM_LE
    (b : ℝ) (hb : 0 < b)
    (m N : ℕ) :
    (∑ i ∈ range N,
      Real.rpow ((m + i + 1 : ℕ) : ℝ)
        (-b - (3 / 2 : ℝ))) ≤
      3 * Real.rpow ((m + 1 : ℕ) : ℝ)
        (-b - (1 / 2 : ℝ)) := by
  by_cases hN : N = 0
  · subst N
    simp [Real.rpow_nonneg]
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  let x : ℝ := ((m + 1 : ℕ) : ℝ)
  let f : ℝ → ℝ :=
    fun u => u ^ (-b - (3 / 2 : ℝ))
  have hx : 1 ≤ x := by
    dsimp [x]
    positivity
  have hx0 : 0 < x := by linarith
  have htail :
      (∑ i ∈ range K,
        Real.rpow ((m + (i + 1) + 1 : ℕ) : ℝ)
          (-b - (3 / 2 : ℝ))) ≤
        ∫ u in Ioi x, f u := by
    have hanti :
        AntitoneOn f
          (Icc ((m + 1 : ℕ) : ℝ)
            ((m + 1 + K : ℕ) : ℝ)) := by
      exact
        (shifted_rpow_tail_antitone b hb).mono
          (by
            intro u hu
            have hpos :
                (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
              positivity
            exact hpos.trans_le hu.1)
    have hint :
        IntegrableOn f (Ioi ((m + 1 : ℕ) : ℝ)) :=
      shifted_rpow_tail_integrable b hb
        ((m + 1 : ℕ) : ℝ) (by positivity)
    have hnon :
        ∀ u ∈ Ioi ((m + 1 : ℕ) : ℝ), 0 ≤ f u :=
      fun u hu => Real.rpow_nonneg hu.le _
    have h :=
      hanti.sum_Ico_le_integral hint hnon
    calc
      (∑ i ∈ range K,
        Real.rpow ((m + (i + 1) + 1 : ℕ) : ℝ)
          (-b - (3 / 2 : ℝ)))
          =
        ∑ n ∈ Ico (m + 1) (m + 1 + K),
          f ((n + 1 : ℕ) : ℝ) := by
            rw [sum_Ico_eq_sum_range]
            apply sum_congr rfl
            intro i hi
            dsimp [f]
            congr 2
            norm_cast
            omega
      _ ≤ ∫ u in Ioi ((m + 1 : ℕ) : ℝ), f u :=
        h
      _ = ∫ u in Ioi x, f u := by rfl
  have hintEq :
      (∫ u in Ioi x, f u) =
        Real.rpow x (-b - (1 / 2 : ℝ)) /
          (b + (1 / 2 : ℝ)) := by
    have h :=
      integral_Ioi_rpow_of_lt
        (a := -b - (3 / 2 : ℝ))
        (c := x) (by linarith) hx0
    dsimp [f]
    rw [h]
    field_simp [show b + (1 / 2 : ℝ) ≠ 0 by linarith]
    ring
  have hden : 0 < b + (1 / 2 : ℝ) := by linarith
  have hrecip :
      1 / (b + (1 / 2 : ℝ)) ≤ 2 := by
    apply (div_le_iff₀ hden).2
    linarith
  have htargetNonneg :
      0 ≤ Real.rpow x (-b - (1 / 2 : ℝ)) :=
    Real.rpow_nonneg hx0.le _
  have htail2 :
      (∫ u in Ioi x, f u) ≤
        2 * Real.rpow x (-b - (1 / 2 : ℝ)) := by
    rw [hintEq, div_eq_mul_inv]
    calc
      Real.rpow x (-b - (1 / 2 : ℝ)) *
          (b + (1 / 2 : ℝ))⁻¹
          ≤ Real.rpow x (-b - (1 / 2 : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left hrecip htargetNonneg
      _ = 2 * Real.rpow x (-b - (1 / 2 : ℝ)) := by ring
  have hfirst :
      Real.rpow x (-b - (3 / 2 : ℝ)) ≤
        Real.rpow x (-b - (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rw [sum_range_succ_comm]
  change
    Real.rpow x (-b - (3 / 2 : ℝ)) +
      (∑ i ∈ range K,
        Real.rpow ((m + (i + 1) + 1 : ℕ) : ℝ)
          (-b - (3 / 2 : ℝ))) ≤ _
  calc
    _ ≤ Real.rpow x (-b - (1 / 2 : ℝ)) +
        2 * Real.rpow x (-b - (1 / 2 : ℝ)) :=
      add_le_add hfirst (htail.trans htail2)
    _ = 3 * Real.rpow x (-b - (1 / 2 : ℝ)) := by ring
    _ = _ := by rfl

/-- One-step shift from base m+1 to the frozen base m+2. -/
theorem NEG_HALF_RPOW_SHIFT_LE
    (a : ℝ) (ha : 0 ≤ a)
    (m : ℕ) :
    Real.rpow ((m + 1 : ℕ) : ℝ) (-a) ≤
      Real.rpow 2 a *
        Real.rpow ((m + 2 : ℕ) : ℝ) (-a) := by
  let x : ℝ := ((m + 1 : ℕ) : ℝ)
  have hx : 1 ≤ x := by
    dsimp [x]
    positivity
  have hx0 : 0 < x := by linarith
  have hhalf :
      (x + 1) / 2 ≤ x := by
    linarith
  have hpos : 0 < (x + 1) / 2 := by positivity
  have h :=
    Real.rpow_le_rpow_of_nonpos
      hpos hhalf (neg_nonpos.mpr ha)
  have hid :
      Real.rpow ((x + 1) / 2) (-a) =
        Real.rpow 2 a * Real.rpow (x + 1) (-a) := by
    rw [Real.div_rpow (by positivity) (by norm_num),
      Real.rpow_neg (by positivity),
      Real.rpow_neg (by norm_num)]
    field_simp [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a,
      Real.rpow_pos_of_pos (by positivity : 0 < x + 1) a]
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 ≤ x + 1)]
    ring_nf
  calc
    Real.rpow ((m + 1 : ℕ) : ℝ) (-a)
        = Real.rpow x (-a) := rfl
    _ ≤ Real.rpow ((x + 1) / 2) (-a) := h
    _ = Real.rpow 2 a * Real.rpow (x + 1) (-a) := hid
    _ = Real.rpow 2 a *
        Real.rpow ((m + 2 : ℕ) : ℝ) (-a) := by
      dsimp [x]
      congr 2
      norm_cast
      omega

/-- Principal-error L1 block has the frozen fixed-tail rate uniformly on
b in [b0,b1]. -/
theorem PRINCIPAL_ERROR_BLOCK_FIXED_TAIL_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 b1 : ℝ)
    (hT : 0 < T) (hb0 : 0 < b0)
    (hb01 : b0 ≤ b1)
    (b : ℝ) (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (m N : ℕ) :
    ‖principalErrorBlock χ T b (hb0.trans_le hbL) m N‖ ≤
      6 * T * b1 * Real.rpow 2 (b0 / 2) *
        tailRate b0 (m + 1) := by
  have hb : 0 < b := hb0.trans_le hbL
  have hb1 : 0 < b1 := hb.trans_le hbR
  have hsum :
      ‖principalErrorBlock χ T b hb m N‖ ≤
        (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((m + i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
    unfold principalErrorBlock
    calc
      ‖∑ i ∈ range N,
          principalErrorL1 χ T b hb (m + i)‖
          ≤ ∑ i ∈ range N,
              ‖principalErrorL1 χ T b hb (m + i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ range N,
          (2 * T) *
            (b * Real.rpow ((m + i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
        apply sum_le_sum
        intro i hi
        exact norm_principalErrorL1_le
          χ T b hT hb (m + i)
      _ = (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((m + i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
        rw [← mul_sum]
        ring
  have hscalar :=
    PRINCIPAL_RPOW_BLOCK_SUM_LE b hb m N
  have hconstNonneg : 0 ≤ 2 * T * b := by positivity
  have hbase1 :
      Real.rpow ((m + 1 : ℕ) : ℝ)
          (-b - (1 / 2 : ℝ)) ≤
        Real.rpow ((m + 1 : ℕ) : ℝ)
          (-(b0 / 2)) := by
    apply Real.rpow_le_rpow_of_exponent_le
      (by positivity)
    linarith
  have hshift :=
    NEG_HALF_RPOW_SHIFT_LE
      (b0 / 2) (by linarith) m
  have hbcoef : b ≤ b1 := hbR
  have hrate :
      Real.rpow ((m + 1 : ℕ) : ℝ)
          (-b - (1 / 2 : ℝ)) ≤
        Real.rpow 2 (b0 / 2) *
          tailRate b0 (m + 1) := by
    calc
      _ ≤ Real.rpow ((m + 1 : ℕ) : ℝ)
          (-(b0 / 2)) := hbase1
      _ ≤ Real.rpow 2 (b0 / 2) *
          Real.rpow ((m + 2 : ℕ) : ℝ)
            (-(b0 / 2)) := hshift
      _ = Real.rpow 2 (b0 / 2) *
          tailRate b0 (m + 1) := by
        simp only [tailRate]
        congr 2
        norm_cast
        omega
  calc
    ‖principalErrorBlock χ T b hb m N‖
        ≤ (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((m + i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := hsum
    _ ≤ (2 * T * b) *
        (3 * Real.rpow ((m + 1 : ℕ) : ℝ)
          (-b - (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hscalar hconstNonneg
    _ = 6 * T * b *
        Real.rpow ((m + 1 : ℕ) : ℝ)
          (-b - (1 / 2 : ℝ)) := by ring
    _ ≤ 6 * T * b1 *
        Real.rpow ((m + 1 : ℕ) : ℝ)
          (-b - (1 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbcoef (by positivity))
        (Real.rpow_nonneg (by positivity) _)
    _ ≤ 6 * T * b1 *
        (Real.rpow 2 (b0 / 2) *
          tailRate b0 (m + 1)) := by
      exact mul_le_mul_of_nonneg_left hrate
        (by positivity)
    _ = 6 * T * b1 * Real.rpow 2 (b0 / 2) *
        tailRate b0 (m + 1) := by ring

end AHVRPNTFixedTailPrincipalErrorBlockBound
end LanglandsAssembly
