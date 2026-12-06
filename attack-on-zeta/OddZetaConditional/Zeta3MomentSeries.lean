import OddZetaConditional.Zeta3CauchyComparison
import OddZetaConditional.Zeta3FiniteEnclosure
import OddZetaConditional.Zeta3MomentQuadratic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Actual shifted zeta-three moments and scalar limiting comparisons

The actual harmonic tails are sums of shifted reciprocal-cube Cauchy
kernels. Finite sums lift these entrywise HasSum statements to arbitrary
real quadratic forms, without a sign restriction on coefficient vectors.

Summable square-energy differences telescope. The positive finite
remainders from Zeta3CauchyComparison then give both limiting square
bounds. The fixed positive beta gaps make the resulting comparisons
strict. No determinant enclosure or arithmetic cofinality is assumed.

PREPARED_SOURCE: static preparation only. No local Lean execution,
native acceptance, final certification, or dual admission is claimed.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3MomentSeries

open Filter
open Zeta3CauchyComparison
open Zeta3FiniteEnclosure
open scoped BigOperators Matrix Topology

/-- The actual moment matrix in dimension m, with harmonic shift s. -/
def actualMoment (m s : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => oddZeta 1 - (harmonic 3 (i.val + j.val + s) : ℝ)

/-- A real quadratic form in an arbitrary finite matrix dimension. -/
def quadratic {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : ℝ :=
  u ⬝ᵥ (A *ᵥ u)

theorem quadratic_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) :
    quadratic (A - B) u = quadratic A u - quadratic B u := by
  simp only [quadratic, Matrix.sub_mulVec, dotProduct_sub]

theorem quadratic_smul {m : ℕ} (a : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) :
    quadratic (a • A) u = a * quadratic A u := by
  simp only [quadratic, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem quadratic_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (u : Fin m → ℝ) : 0 ≤ quadratic A u := by
  simpa only [quadratic, star_trivial] using hA.dotProduct_mulVec_nonneg u

theorem quadratic_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (u : Fin m → ℝ) (hu : u ≠ 0) : 0 < quadratic A u := by
  simpa only [quadratic, star_trivial] using hA.dotProduct_mulVec_pos hu

theorem actualMoment_isHermitian (m s : ℕ) : (actualMoment m s).IsHermitian := by
  change (actualMoment m s)ᴴ = actualMoment m s
  ext i j
  simp [actualMoment, Matrix.conjTranspose_apply, Nat.add_comm]

/-- The unshifted object is exactly the matrix used in MomentQuadratic. -/
theorem actualMoment_zero_eq (n : ℕ) :
    actualMoment (n + 1) 0 =
      Zeta3MomentQuadratic.momentMatrix n (oddZeta 1) := by
  ext i j
  simp [actualMoment, Zeta3MomentQuadratic.momentMatrix]

theorem quadratic_actualMoment_zero (n : ℕ) (u : Fin (n + 1) → ℝ) :
    quadratic (actualMoment (n + 1) 0) u =
      Zeta3MomentQuadratic.energy (oddZeta 1) u := by
  rw [actualMoment_zero_eq]
  rfl

private theorem partialSum_eq_harmonic (N : ℕ) :
    (∑ r ∈ Finset.range N, reciprocal r) = (harmonic 3 N : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (show
      (∑ r ∈ Finset.range N, 1 / (((r + 1 : ℕ) : ℚ) ^ 3)) =
        harmonic 3 N from rfl)
  simpa [reciprocal] using h

private theorem reciprocal_hasSum : HasSum reciprocal (oddZeta 1) := by
  rw [zeta3_real_tsum]
  exact reciprocal_summable.hasSum

/-- Every ordinary harmonic tail has the actual zeta value as its sum. -/
theorem reciprocal_tail_hasSum (N : ℕ) :
    HasSum (fun r : ℕ => reciprocal (r + N))
      (oddZeta 1 - (harmonic 3 N : ℝ)) := by
  have h := (hasSum_nat_add_iff' N).2 reciprocal_hasSum
  rw [partialSum_eq_harmonic] at h
  exact h

/-- Exact entrywise series for every dimension and every natural shift. -/
theorem cubeEntry_hasSum (m s : ℕ) (i j : Fin m) :
    HasSum (fun r : ℕ =>
      cubeKernel m ((s : ℝ) + (r : ℝ) + 1) i j) (actualMoment m s i j) := by
  have h := reciprocal_tail_hasSum (i.val + j.val + s)
  change HasSum (fun r : ℕ =>
    cubeKernel m ((s : ℝ) + (r : ℝ) + 1) i j)
      (oddZeta 1 - (harmonic 3 (i.val + j.val + s) : ℝ))
  refine h.congr_fun ?_
  intro r
  simp only [cubeKernel_apply, reciprocal, Nat.cast_add, Nat.cast_one,
    add_assoc, add_comm, add_left_comm]

theorem cubeEntry_tsum (m s : ℕ) (i j : Fin m) :
    (∑' r : ℕ, cubeKernel m ((s : ℝ) + (r : ℝ) + 1) i j) =
      actualMoment m s i j :=
  (cubeEntry_hasSum m s i j).tsum_eq

/-- A finite quadratic form commutes with an entrywise convergent series. -/
private theorem quadratic_hasSum {m : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (h : ∀ i j, HasSum (fun r => A r i j) (B i j)) :
    HasSum (fun r => quadratic (A r) u) (quadratic B u) := by
  simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  exact ((h i j).mul_right (u j)).mul_left (u i)

private theorem quadratic_summable {m : ℕ}
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (h : ∀ i j, Summable (fun r => A r i j)) :
    Summable (fun r => quadratic (A r) u) := by
  simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply summable_sum
  intro i _
  apply summable_sum
  intro j _
  exact ((h i j).mul_right (u j)).mul_left (u i)

/-- The signed coefficient products are handled by finite linearity,
not by an entrywise inequality. -/
theorem cubeEnergy_hasSum (m s : ℕ) (u : Fin m → ℝ) :
    HasSum (fun r : ℕ => quadratic (cubeKernel m ((s : ℝ) + (r : ℝ) + 1)) u)
      (quadratic (actualMoment m s) u) := by
  apply quadratic_hasSum
  exact cubeEntry_hasSum m s

theorem cubeEnergy_tsum (m s : ℕ) (u : Fin m → ℝ) :
    (∑' r : ℕ, quadratic (cubeKernel m ((s : ℝ) + (r : ℝ) + 1)) u) =
      quadratic (actualMoment m s) u :=
  (cubeEnergy_hasSum m s u).tsum_eq

/-- Explicit scalar convergence of the finite cube-energy sums. -/
theorem cubeEnergy_partialSums_tendsto (m s : ℕ) (u : Fin m → ℝ) :
    Tendsto (fun N : ℕ =>
      ∑ r ∈ Finset.range N,
        quadratic (cubeKernel m ((s : ℝ) + (r : ℝ) + 1)) u)
      atTop (𝓝 (quadratic (actualMoment m s) u)) :=
  (cubeEnergy_hasSum m s u).tendsto_sum_nat

private theorem squareEntry_summable (m s : ℕ) (i j : Fin m) :
    Summable (fun r : ℕ => squareKernel m ((s : ℝ) + (r : ℝ)) i j) := by
  have hbase : Summable (fun r : ℕ => 1 / (r : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h := (summable_nat_add_iff (i.val + j.val + s)).2 hbase
  refine h.congr ?_
  intro r
  simp only [squareKernel_apply, Nat.cast_add, add_assoc, add_comm, add_left_comm]

theorem squareEnergy_summable (m s : ℕ) (u : Fin m → ℝ) :
    Summable (fun r : ℕ => quadratic (squareKernel m ((s : ℝ) + (r : ℝ))) u) := by
  apply quadratic_summable
  exact squareEntry_summable m s

/-- The square boundary term in both finite telescoping bounds vanishes. -/
theorem squareEnergy_tendsto_zero (m s : ℕ) (u : Fin m → ℝ) :
    Tendsto (fun r : ℕ => quadratic (squareKernel m ((s : ℝ) + (r : ℝ))) u)
      atTop (𝓝 0) :=
  (squareEnergy_summable m s u).tendsto_atTop_zero

private theorem halfDifference_hasSum (f : ℕ → ℝ) (hf : Summable f) :
    HasSum (fun r => (1 / 2 : ℝ) * (f r - f (r + 1))) ((1 / 2 : ℝ) * f 0) := by
  have ht : Summable (fun r : ℕ => f (r + 1)) :=
    (summable_nat_add_iff 1).2 hf
  have hh := hf.hasSum.sub ht.hasSum
  have hs : (∑' r : ℕ, f r) - (∑' r : ℕ, f (r + 1)) = f 0 := by
    have hsplit := hf.tsum_eq_zero_add
    linarith only [hsplit]
  rw [hs] at hh
  exact hh.mul_left (1 / 2 : ℝ)

/-- Exact scalar telescoping after summability has been proved. -/
theorem squareDifference_hasSum (m s : ℕ) (u : Fin m → ℝ) :
    HasSum (fun r : ℕ => (1 / 2 : ℝ) *
      (quadratic (squareKernel m ((s : ℝ) + (r : ℝ))) u -
        quadratic (squareKernel m ((s : ℝ) + ((r + 1 : ℕ) : ℝ))) u))
      ((1 / 2 : ℝ) * quadratic (squareKernel m (s : ℝ)) u) := by
  simpa only [Nat.cast_zero, add_zero] using
    halfDifference_hasSum
      (fun r : ℕ => quadratic (squareKernel m ((s : ℝ) + (r : ℝ))) u)
      (squareEnergy_summable m s u)

private theorem lower_step (m s r : ℕ) (u : Fin m → ℝ) :
    (1 / 2 : ℝ) *
      (quadratic (squareKernel m (((s + 1 : ℕ) : ℝ) + (r : ℝ))) u -
        quadratic (squareKernel m (((s + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ))) u) ≤
      quadratic (cubeKernel m ((s : ℝ) + (r : ℝ) + 1)) u := by
  have ha : 0 < (s : ℝ) + (r : ℝ) + 1 := by positivity
  have h := quadratic_nonneg
    (lower_remainder_posDef m ((s : ℝ) + (r : ℝ) + 1) ha).posSemidef u
  rw [quadratic_sub, quadratic_smul, quadratic_sub] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm]
    using sub_nonneg.mp h

private theorem upper_step (m s r : ℕ) (hs : 0 < s) (u : Fin m → ℝ) :
    quadratic (cubeKernel m ((s : ℝ) + (r : ℝ) + 1)) u ≤
      (1 / 2 : ℝ) *
        (quadratic (squareKernel m ((s : ℝ) + (r : ℝ))) u -
          quadratic (squareKernel m ((s : ℝ) + ((r + 1 : ℕ) : ℝ))) u) := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have ha : 0 < (s : ℝ) + (r : ℝ) := by positivity
  have h := quadratic_nonneg
    (upper_remainder_posDef m ((s : ℝ) + (r : ℝ)) ha).posSemidef u
  rw [quadratic_sub, quadratic_smul, quadratic_sub] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc]
    using sub_nonneg.mp h

/-- The lower limiting square bound, valid for every natural shift. -/
theorem lower_square_bound (m s : ℕ) (u : Fin m → ℝ) :
    (1 / 2 : ℝ) * quadratic (squareKernel m ((s : ℝ) + 1)) u ≤
      quadratic (actualMoment m s) u := by
  have h := hasSum_le (fun r => lower_step m s r u)
    (squareDifference_hasSum m (s + 1) u) (cubeEnergy_hasSum m s u)
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The upper limiting square bound requires a strictly positive shift. -/
theorem upper_square_bound (m s : ℕ) (hs : 0 < s) (u : Fin m → ℝ) :
    quadratic (actualMoment m s) u ≤
      (1 / 2 : ℝ) * quadratic (squareKernel m (s : ℝ)) u := by
  exact hasSum_le (fun r => upper_step m s r hs u)
    (cubeEnergy_hasSum m s u) (squareDifference_hasSum m s u)

theorem actualMoment_lower_square_posSemidef (m : ℕ) :
    (actualMoment m 0 - (1 / 2 : ℝ) • squareKernel m 1).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (actualMoment_isHermitian m 0).sub
      (((squareKernel_posDef m 1 (by norm_num)).smul
        (by norm_num : (0 : ℝ) < 1 / 2)).isHermitian)
  · intro u
    have h := lower_square_bound m 0 u
    simp only [Nat.cast_zero, zero_add] at h
    simpa only [quadratic, star_trivial, Matrix.sub_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      using sub_nonneg.mpr h

theorem shiftTwo_upper_square_posSemidef (m : ℕ) :
    ((1 / 2 : ℝ) • squareKernel m 2 - actualMoment m 2).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (((squareKernel_posDef m 2 (by norm_num)).smul
        (by norm_num : (0 : ℝ) < 1 / 2)).isHermitian).sub
      (actualMoment_isHermitian m 2)
  · intro u
    have h := upper_square_bound m 2 (by decide) u
    norm_num only [Nat.cast_ofNat] at h
    simpa only [quadratic, star_trivial, Matrix.sub_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      using sub_nonneg.mpr h

/-- Strictness comes from the fixed lower beta gap after the limit. -/
theorem beta_lt_actualMoment (m : ℕ) (u : Fin m → ℝ) (hu : u ≠ 0) :
    quadratic (betaMatrix m) u < quadratic (actualMoment m 0) u := by
  have hg := quadratic_pos (lower_beta_gap_posDef m) u hu
  rw [quadratic_sub, quadratic_smul] at hg
  have hb := lower_square_bound m 0 u
  simp only [Nat.cast_zero, zero_add] at hb
  linarith

/-- The upper beta comparison uses harmonic shift exactly two. -/
theorem shiftTwo_lt_beta (m : ℕ) (u : Fin m → ℝ) (hu : u ≠ 0) :
    quadratic (actualMoment m 2) u < quadratic (betaMatrix m) u := by
  have hg := quadratic_pos (upper_beta_gap_posDef m) u hu
  rw [quadratic_sub, quadratic_smul] at hg
  have hb := upper_square_bound m 2 (by decide) u
  norm_num only [Nat.cast_ofNat] at hb
  linarith

theorem actualMoment_sub_beta_posDef (m : ℕ) :
    (actualMoment m 0 - betaMatrix m).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (actualMoment_isHermitian m 0).sub (betaMatrix_posDef m).isHermitian
  · intro u hu
    simpa only [quadratic, star_trivial, Matrix.sub_mulVec, dotProduct_sub]
      using sub_pos.mpr (beta_lt_actualMoment m u hu)

theorem beta_sub_shiftTwo_posDef (m : ℕ) :
    (betaMatrix m - actualMoment m 2).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (betaMatrix_posDef m).isHermitian.sub (actualMoment_isHermitian m 2)
  · intro u hu
    simpa only [quadratic, star_trivial, Matrix.sub_mulVec, dotProduct_sub]
      using sub_pos.mpr (shiftTwo_lt_beta m u hu)

/-- Each shifted actual moment matrix is itself positive definite. -/
theorem actualMoment_posDef (m s : ℕ) : (actualMoment m s).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact actualMoment_isHermitian m s
  · intro u hu
    have hs : 0 < (s : ℝ) + 1 := by positivity
    have hp := quadratic_pos (squareKernel_posDef m ((s : ℝ) + 1) hs) u hu
    have h := lt_of_lt_of_le
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hp) (lower_square_bound m s u)
    simpa only [quadratic, star_trivial] using h

private theorem actualMoment_succ_succ (m : ℕ) (i j : Fin m) :
    actualMoment (m + 1) 0 i.succ j.succ = actualMoment m 2 i j := by
  simp only [actualMoment, Matrix.of_apply, Fin.val_succ, Nat.add_zero]
  rw [show (i.val + 1) + (j.val + 1) = i.val + j.val + 2 by omega]

/-- Multiplication of a coefficient polynomial by t shifts both indices.
This is the exact finite bridge needed for the eventual upper test vector. -/
theorem quadratic_cons_zero (m : ℕ) (u : Fin m → ℝ) :
    quadratic (actualMoment (m + 1) 0)
        (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) 0 u) =
      quadratic (actualMoment m 2) u := by
  simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, actualMoment_succ_succ]

end AttackOnZeta.Zeta3MomentSeries
