import HLChan.PrimeRoot.Spine.Quadrature

/-!
The four-block identities (268) for positive shifts. Only ordinary counts and
the real, unrounded reference obey these identities without boundary errors.
The comparison (269) includes a squared version over a whole family of rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def expectedHits (D : Finset ℕ) (x : ℕ) : ℝ :=
  (ShiftPattern.mk D).singularSeries * densitySum D x

private def ordinaryHit (D : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ d ∈ D, (n + d).Prime then 1 else 0

private theorem ordinary_sum (D : Finset ℕ) (x : ℕ) :
    (primeTupleCount ⟨D⟩ x : ℝ) = ∑ n ∈ Finset.Icc 1 x, ordinaryHit D n := by
  unfold ordinaryHit
  rw [← Finset.sum_filter (s := Finset.Icc 1 x) (p := fun n => ∀ d ∈ D, (n + d).Prime)
    (f := fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one] <;> rfl

private theorem ordinary_shift (D : Finset ℕ) (x n : ℕ) :
    ordinaryHit (shift x D) n = ordinaryHit D (x + n) := by
  have he : (∀ j ∈ shift x D, (n + j).Prime) ↔ ∀ d ∈ D, (x + n + d).Prime := by
    constructor
    · intro h d hd
      rw [show x + n + d = n + (x + d) by omega]
      exact h (x + d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
    · intro h j hj
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
      rw [show n + (x + d) = x + n + d by omega]
      exact h d hd
  simp only [ordinaryHit, he]

theorem countDensity_shift (D : Finset ℕ) (x n : ℕ) :
    countDensity (shift x D) n = countDensity D (x + n) := by
  have hi : Function.Injective (fun d : ℕ => x + d) := fun _ _ h => Nat.add_left_cancel h
  unfold countDensity Composite194.shift
  rw [Finset.prod_image hi.injOn]
  refine Finset.prod_congr rfl ?_
  intro d _
  rw [show n + (x + d) = x + n + d by omega]

private theorem blocks_from_one (g : ℕ → ℝ) (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, g n) = ∑ n ∈ Finset.range x, g (n + 1) := by
  have he : Finset.Icc 1 x = Finset.Ico 1 (x + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [he, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl (fun n _ => congrArg g (Nat.add_comm 1 n))

private theorem blocks_add (g : Finset ℕ → ℕ → ℝ)
    (hs : ∀ (D : Finset ℕ) (x n : ℕ), g (Composite194.shift x D) n = g D (x + n))
    (D : Finset ℕ) (x y : ℕ) :
    (∑ n ∈ Finset.Icc 1 (x + y), g D n) =
      (∑ n ∈ Finset.Icc 1 x, g D n) + ∑ n ∈ Finset.Icc 1 y, g (shift x D) n := by
  rw [blocks_from_one (g D) (x + y), blocks_from_one (g D) x,
    blocks_from_one (g (shift x D)) y, Finset.sum_range_add]
  refine congrArg (fun z : ℝ => (∑ n ∈ Finset.range x, g D (n + 1)) + z) ?_
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [hs, Nat.add_assoc]

/-- Each child interval restarts at 1 with all shifts increased by x. -/
theorem primeTupleCount_add (D : Finset ℕ) (x y : ℕ) :
    (primeTupleCount ⟨D⟩ (x + y) : ℝ) =
      (primeTupleCount ⟨D⟩ x : ℝ) + (primeTupleCount ⟨shift x D⟩ y : ℝ) := by
  simp only [ordinary_sum]
  exact blocks_add ordinaryHit ordinary_shift D x y

theorem densitySum_add (D : Finset ℕ) (x y : ℕ) :
    densitySum D (x + y) = densitySum D x + densitySum (shift x D) y :=
  blocks_add countDensity countDensity_shift D x y

theorem expectedHits_add (D : Finset ℕ) (x y : ℕ) :
    expectedHits D (x + y) = expectedHits D x + expectedHits (shift x D) y := by
  unfold expectedHits
  rw [densitySum_add, mul_add, singularSeries_shift]

private theorem four_from_add (F : Finset ℕ → ℕ → ℝ)
    (h : ∀ (D : Finset ℕ) (x y : ℕ), F D (x + y) = F D x + F (Composite194.shift x D) y)
    (D : Finset ℕ) (x : ℕ) :
    F D (4 * x) = ∑ i : Fin 4, F (shift (i.val * x) D) x := by
  have hzero : F D 0 = 0 := by
    have hz : Composite194.shift 0 D = D := by simp [Composite194.shift]
    have he := h D 0 0
    rw [zero_add, hz] at he
    linarith only [he]
  have hg (b : ℕ) : F D (b * x) =
      ∑ i ∈ Finset.range b, F (shift (i * x) D) x := by
    induction b with
    | zero => simp [hzero]
    | succ b ih =>
      rw [Nat.succ_mul, h, ih, Finset.sum_range_succ]
  have hi : Function.Injective (fun i : Fin 4 => i.val) := fun _ _ he => Fin.ext he
  have him : (Finset.univ : Finset (Fin 4)).image (fun i => i.val) = Finset.range 4 := by
    ext n
    constructor
    · intro hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr i.isLt
    · intro hn
      exact Finset.mem_image.mpr ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩
  rw [hg, ← him, Finset.sum_image hi.injOn]

theorem primeTupleCount_four (D : Finset ℕ) (x : ℕ) :
    (primeTupleCount ⟨D⟩ (4 * x) : ℝ) =
      ∑ i : Fin 4, (primeTupleCount ⟨shift (i.val * x) D⟩ x : ℝ) :=
  four_from_add (fun E y => (primeTupleCount ⟨E⟩ y : ℝ)) primeTupleCount_add D x

theorem expectedHits_four (D : Finset ℕ) (x : ℕ) :
    expectedHits D (4 * x) = ∑ i : Fin 4, expectedHits (shift (i.val * x) D) x :=
  four_from_add expectedHits expectedHits_add D x

def centerError (D : Finset ℕ) (x : ℕ) (a : ℝ) : ℝ :=
  (primeTupleCount ⟨D⟩ x : ℝ) - a * expectedHits D x

/-- Prefix subtraction for the same scalar at both lengths, as in (251). -/
theorem centerError_translate (D : Finset ℕ) (x y : ℕ) (a : ℝ) :
    centerError D x a = centerError D (x + y) a - centerError (shift x D) y a := by
  unfold centerError
  rw [primeTupleCount_add, expectedHits_add]
  ring

/-- Equation (269) with an absolute value on the reference, so no sign
condition on the singular series is required for this comparison. -/
theorem count_center_step (D : Finset ℕ) (x : ℕ) (a b : ℝ) :
    |a - b| * |expectedHits D (4 * x)| ≤
      |centerError D (4 * x) b| + ∑ i : Fin 4, |centerError (shift (i.val * x) D) x a| := by
  unfold centerError
  rw [primeTupleCount_four, expectedHits_four, ← abs_mul]
  exact four_block_center_bound
    (fun i => (primeTupleCount ⟨shift (i.val * x) D⟩ x : ℝ))
    (fun i => expectedHits (shift (i.val * x) D) x) a b

private theorem square_parent_children (p : ℝ) (q : Fin 4 → ℝ) :
    (|p| + ∑ i, |q i|) ^ 2 ≤ 5 * (p ^ 2 + ∑ i, q i ^ 2) := by
  have hc : (∑ i, |q i|) ^ 2 ≤ 4 * ∑ i, q i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun _ => (1 : ℝ)) (fun i => |q i|)
    simpa [sq_abs] using h
  have hs := sq_nonneg (4 * |p| - ∑ i, |q i|)
  nlinarith only [hc, hs, sq_abs p]

/-- Squared center comparison over any set of parent rows. Each family
of translated child rows is injectively indexed by the original D. -/
theorem count_center_squares (S : Finset (Finset ℕ)) (x : ℕ) (a b : ℝ) :
    (a - b) ^ 2 * (∑ D ∈ S, expectedHits D (4 * x) ^ 2) ≤
      5 * ((∑ D ∈ S, centerError D (4 * x) b ^ 2) +
        ∑ i : Fin 4, ∑ D ∈ S, centerError (shift (i.val * x) D) x a ^ 2) := by
  have hs : (∑ i : Fin 4, ∑ D ∈ S, centerError (shift (i.val * x) D) x a ^ 2) =
      ∑ D ∈ S, ∑ i : Fin 4, centerError (shift (i.val * x) D) x a ^ 2 := Finset.sum_comm
  rw [Finset.mul_sum, hs, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro D _
  have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (count_center_step D x a b) 2
  rw [mul_pow, sq_abs, sq_abs] at h
  exact h.trans (square_parent_children (centerError D (4 * x) b)
    (fun i => centerError (shift (i.val * x) D) x a))

end MasterPackage.HardyLittlewood.PrimeRoot
