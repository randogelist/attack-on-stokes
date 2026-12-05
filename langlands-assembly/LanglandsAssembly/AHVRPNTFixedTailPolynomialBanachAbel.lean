import LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPolynomialBanachAbel

open Finset
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailKernel

/-!
# Polynomial-growth Banach Abel bound

The original Banach-Abel lemma assumed a uniform bound on the cumulative
sequence.  The actual AHVRPNT boundary sequence has the sharper but growing
bound

  ||A_n|| <= C (n+2)^a.

The shifted power weight is

  boundaryWeight b n = (n+2)^(-b).

For 0 <= a < b, the exact boundary Abel identity and the scalar fixed-tail
kernel give a block estimate independent of the block length:

  ||sum_i w_{m+i}(A_{m+i+1}-A_{m+i})||
    <= C K(a,b) (m+2)^(a-b),

with

  K(a,b) = 2^a + 2 + fixedTailCoefficient a b.

This is exactly the growth regime needed by the frozen fixed-tail target.
No arithmetic, AHVRPNT, RH, GRH, PLSI, HVR, or Ramanujan premise is used.
-/

/-- Explicit constant for the polynomial-growth Abel estimate. -/
def polynomialAbelCoefficient (a b : ℝ) : ℝ :=
  (2 : ℝ) ^ a + 2 + fixedTailCoefficient a b

theorem polynomialAbelCoefficient_nonneg
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b) :
    0 ≤ polynomialAbelCoefficient a b := by
  unfold polynomialAbelCoefficient
  have hc := fixedTailCoefficient_nonneg a b ha hb.le hab
  have hp : 0 ≤ (2 : ℝ) ^ a := Real.rpow_nonneg (by norm_num) _
  linarith

private theorem shifted_rpow_growth_weight_le
    (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a < b) (hx : 1 ≤ x) (hxy : x ≤ y) :
    y ^ (-b) * (y + 1) ^ a ≤
      (2 : ℝ) ^ a * x ^ (a - b) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hy2 : y + 1 ≤ 2 * y := by linarith
  have hpow :
      (y + 1) ^ a ≤ (2 * y) ^ a :=
    Real.rpow_le_rpow (by positivity) hy2 ha
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hy0.le] at hpow
  have hneg : a - b ≤ 0 := by linarith
  have hxyPow :
      y ^ (a - b) ≤ x ^ (a - b) :=
    Real.rpow_le_rpow_of_nonpos hx0 hxy hneg
  calc
    y ^ (-b) * (y + 1) ^ a
        ≤ y ^ (-b) * ((2 : ℝ) ^ a * y ^ a) :=
      mul_le_mul_of_nonneg_left hpow
        (Real.rpow_nonneg hy0.le _)
    _ = (2 : ℝ) ^ a * (y ^ (-b) * y ^ a) := by ring
    _ = (2 : ℝ) ^ a * y ^ (a - b) := by
      rw [← Real.rpow_add hy0]
      congr 2
      ring
    _ ≤ (2 : ℝ) ^ a * x ^ (a - b) :=
      mul_le_mul_of_nonneg_left hxyPow
        (Real.rpow_nonneg (by norm_num) _)

private theorem shifted_start_growth_weight_le
    (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    y ^ (-b) * x ^ a ≤ x ^ (a - b) := by
  have hx0 : 0 < x := by linarith
  have hweight :
      y ^ (-b) ≤ x ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  calc
    y ^ (-b) * x ^ a ≤ x ^ (-b) * x ^ a :=
      mul_le_mul_of_nonneg_right hweight
        (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a - b) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring

/-- Generic polynomial-growth estimate for the shifted boundary weights. -/
theorem norm_boundary_weighted_increment_block_poly_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (C a b : ℝ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (hA : ∀ n : ℕ,
      ‖A n‖ ≤ C * Real.rpow ((n + 2 : ℕ) : ℝ) a)
    (m N : ℕ) :
    ‖weightedIncrementBlock A (boundaryWeight b) m N‖ ≤
      C * polynomialAbelCoefficient a b *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) := by
  by_cases hN : N = 0
  · subst N
    simp [weightedIncrementBlock, polynomialAbelCoefficient,
      hC, fixedTailCoefficient_nonneg a b ha hb.le hab,
      Real.rpow_nonneg]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let x : ℝ := ((m + 2 : ℕ) : ℝ)
  let y : ℝ := ((m + N + 1 : ℕ) : ℝ)
  have hx : 1 ≤ x := by
    dsimp [x]
    positivity
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ y := by
    dsimp [x, y]
    exact_mod_cast (show m + 2 ≤ m + N + 1 by omega)
  have hy0 : 0 < y := hx0.trans_le hxy
  have hweightEnd :
      boundaryWeight b (m + (N - 1)) = y ^ (-b) := by
    unfold boundaryWeight powerWeight
    dsimp [y]
    congr 2
    norm_cast
    omega
  have hAstart :
      ‖A m‖ ≤ C * x ^ a := by
    simpa [x] using hA m
  have hAend :
      ‖A (m + N)‖ ≤ C * (y + 1) ^ a := by
    have h := hA (m + N)
    dsimp [y]
    norm_num at h ⊢
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
  have hEndDiff :
      ‖A (m + N) - A m‖ ≤
        C * ((y + 1) ^ a + x ^ a) := by
    calc
      ‖A (m + N) - A m‖ ≤ ‖A (m + N)‖ + ‖A m‖ :=
        norm_sub_le _ _
      _ ≤ C * (y + 1) ^ a + C * x ^ a :=
        add_le_add hAend hAstart
      _ = C * ((y + 1) ^ a + x ^ a) := by ring
  have hEnd :
      ‖boundaryWeight b (m + (N - 1)) •
          (A (m + N) - A m)‖ ≤
        C * ((2 : ℝ) ^ a + 1) * x ^ (a - b) := by
    rw [norm_smul, Real.norm_eq_abs, hweightEnd,
      abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
    calc
      y ^ (-b) * ‖A (m + N) - A m‖
          ≤ y ^ (-b) *
              (C * ((y + 1) ^ a + x ^ a)) :=
        mul_le_mul_of_nonneg_left hEndDiff
          (Real.rpow_nonneg hy0.le _)
      _ = C * (y ^ (-b) * (y + 1) ^ a +
          y ^ (-b) * x ^ a) := by ring
      _ ≤ C * ((2 : ℝ) ^ a * x ^ (a - b) +
          x ^ (a - b)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (shifted_rpow_growth_weight_le
              a b x y ha hb hab hx hxy)
            (shifted_start_growth_weight_le
              a b x y ha hb hx hxy))
          hC
      _ = C * ((2 : ℝ) ^ a + 1) * x ^ (a - b) := by ring
  have hKernelSum :
      (∑ i ∈ range (N - 1),
          fixedTailKernel a b (x + i)) ≤
        fixedTailCoefficient a b * x ^ (a - b) := by
    exact FIXED_TAIL_KERNEL_SUM_LE_START
      a b x ha hb hab hx (N - 1)
  have hStepSum :
      (∑ i ∈ range (N - 1),
          fixedTailStep b (x + i)) ≤
        x ^ (-b) := by
    have h := FIXED_TAIL_KERNEL_SUM_LE_START
      0 b x (by norm_num) hb (by linarith) hx (N - 1)
    simpa [fixedTailKernel, fixedTailCoefficient, hb.ne'] using h
  have hInterior :
      ‖∑ i ∈ range (N - 1),
          (boundaryWeight b (m + i + 1) -
            boundaryWeight b (m + i)) •
            (A (m + i + 1) - A m)‖ ≤
        C * (fixedTailCoefficient a b + 1) *
          x ^ (a - b) := by
    calc
      _ ≤ ∑ i ∈ range (N - 1),
          ‖(boundaryWeight b (m + i + 1) -
            boundaryWeight b (m + i)) •
            (A (m + i + 1) - A m)‖ :=
        norm_sum_le _ _
      _ = ∑ i ∈ range (N - 1),
          fixedTailStep b (x + i) *
            ‖A (m + i + 1) - A m‖ := by
        apply sum_congr rfl
        intro i hi
        rw [norm_smul, Real.norm_eq_abs]
        have hbw :
            boundaryWeight b (m + i) -
                boundaryWeight b (m + i + 1) =
              fixedTailStep b (x + i) := by
          unfold boundaryWeight powerWeight fixedTailStep
          dsimp [x]
          push_cast
          ring
        rw [show boundaryWeight b (m + i + 1) -
              boundaryWeight b (m + i) =
              -(fixedTailStep b (x + i)) by linarith [hbw],
            abs_neg, abs_of_nonneg
              (fixedTailStep_nonneg b (x + i) hb.le (by positivity))]
      _ ≤ ∑ i ∈ range (N - 1),
          C * (fixedTailKernel a b (x + i) +
            x ^ a * fixedTailStep b (x + i)) := by
        apply sum_le_sum
        intro i hi
        have hAi :
            ‖A (m + i + 1)‖ ≤
              C * (x + i + 1) ^ a := by
          have h := hA (m + i + 1)
          dsimp [x]
          push_cast at h ⊢
          simpa [add_assoc, add_comm, add_left_comm] using h
        have hDiff :
            ‖A (m + i + 1) - A m‖ ≤
              C * ((x + i + 1) ^ a + x ^ a) := by
          calc
            _ ≤ ‖A (m + i + 1)‖ + ‖A m‖ :=
              norm_sub_le _ _
            _ ≤ C * (x + i + 1) ^ a + C * x ^ a :=
              add_le_add hAi hAstart
            _ = C * ((x + i + 1) ^ a + x ^ a) := by ring
        have hs :
            0 ≤ fixedTailStep b (x + i) :=
          fixedTailStep_nonneg b (x + i) hb.le (by positivity)
        calc
          fixedTailStep b (x + i) *
              ‖A (m + i + 1) - A m‖
              ≤ fixedTailStep b (x + i) *
                  (C * ((x + i + 1) ^ a + x ^ a)) :=
            mul_le_mul_of_nonneg_left hDiff hs
          _ = C * (fixedTailKernel a b (x + i) +
              x ^ a * fixedTailStep b (x + i)) := by
            unfold fixedTailKernel
            ring
      _ = C * ((∑ i ∈ range (N - 1),
            fixedTailKernel a b (x + i)) +
          x ^ a * (∑ i ∈ range (N - 1),
            fixedTailStep b (x + i))) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        ring
      _ ≤ C * (fixedTailCoefficient a b * x ^ (a - b) +
          x ^ a * x ^ (-b)) := by
        apply mul_le_mul_of_nonneg_left
        · exact add_le_add hKernelSum
            (mul_le_mul_of_nonneg_left hStepSum
              (Real.rpow_nonneg hx0.le _))
        · exact hC
      _ = C * (fixedTailCoefficient a b + 1) *
          x ^ (a - b) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
  rw [weightedIncrementBlock_by_parts]
  calc
    ‖boundaryWeight b (m + (N - 1)) •
        (A (m + N) - A m) -
      ∑ i ∈ range (N - 1),
        (boundaryWeight b (m + i + 1) -
          boundaryWeight b (m + i)) •
          (A (m + i + 1) - A m)‖
        ≤
      ‖boundaryWeight b (m + (N - 1)) •
        (A (m + N) - A m)‖ +
      ‖∑ i ∈ range (N - 1),
        (boundaryWeight b (m + i + 1) -
          boundaryWeight b (m + i)) •
          (A (m + i + 1) - A m)‖ :=
      norm_sub_le _ _
    _ ≤ C * ((2 : ℝ) ^ a + 1) * x ^ (a - b) +
        C * (fixedTailCoefficient a b + 1) * x ^ (a - b) :=
      add_le_add hEnd hInterior
    _ = C * polynomialAbelCoefficient a b * x ^ (a - b) := by
      unfold polynomialAbelCoefficient
      ring
    _ = C * polynomialAbelCoefficient a b *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) := by
      rfl

end AHVRPNTFixedTailPolynomialBanachAbel
end LanglandsAssembly
