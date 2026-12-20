import Spine.CorrectionSum
import Spine.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
BX04. Assemble the integer form [I] from the partial fraction identity [PF],
the scaled coefficients [V], the correction zeros and the elimination rows.
-/

namespace OddZetaTwoThirds

/-- Data for a single test. The order attached to x k is 2 k + 1.
The same rational array a occurs in the expansion, the correction zeros
and every elimination row. -/
structure PolarExpansion (x : ℕ → ℝ) (N : ℕ) (I : Finset ℕ) (n : ℕ) (value : ℝ) where
  d : ℕ
  B : Finset ℕ
  sh : ℕ → Finset ℚ
  w : ℕ → ℕ → ℤ
  a : ℕ → ℕ → ℕ → ℚ
  hd : ∀ u : ℕ, 0 < u → u ≤ n → u ∣ d
  hθ : ∀ b ∈ B, ∀ θ ∈ sh b, 0 < θ ∧ θ < 1
  hV : ∀ b ∈ B, ∀ j ≤ n, ∀ i ∈ Finset.Icc 1 (2 * N + 1), ∃ z : ℤ,
    (d : ℚ) ^ (2 * N + 1 - i) * a b i j = (z : ℚ)
  hz : ∀ b ∈ B, ∀ θ ∈ sh b, ∀ k ≤ n, ∀ l < k,
    (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 (2 * N + 1),
      a b i j / ((l : ℚ) + θ - k + j) ^ i) = 0
  helim : ∀ k ∈ I, ∀ j ∈ Finset.range (n + 1),
    (∑ b ∈ B, (w b (2 * k + 1) : ℚ) * a b (2 * k + 1) j) = 0
  expansion : value = (Poles.constantTerm n d (2 * N + 1) B sh a : ℝ) +
    ∑ k ∈ Finset.Icc 1 N, (Poles.coeff n d (2 * N + 1) B w a (2 * k + 1) : ℝ) * x k

namespace PolarExpansion

variable {x : ℕ → ℝ} {N : ℕ} {I : Finset ℕ} {n : ℕ} {value : ℝ}

/-- The elimination equation at each pole survives summation over the
poles and multiplication by the common scale. -/
theorem coeff_eq_zero (e : PolarExpansion x N I n value) {k : ℕ} (hk : k ∈ I) :
    Poles.coeff n e.d (2 * N + 1) e.B e.w e.a (2 * k + 1) = 0 := by
  unfold Poles.coeff
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  calc
    _ = (e.d : ℚ) ^ (2 * N + 1) *
        ∑ b ∈ e.B, (e.w b (2 * k + 1) : ℚ) * e.a b (2 * k + 1) j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = 0 := by rw [e.helim k hk j hj, mul_zero]

/-- [I] The signed constant term is integral and only the uneliminated
odd orders contribute. For each such order its reduced numerator supplies
the integer coefficient. -/
theorem integer_form (e : PolarExpansion x N I n value) :
    ∃ (c : ℤ) (b : ℕ → ℤ),
      value = (c : ℝ) + ∑ k ∈ Finset.Icc 1 N \ I, (b k : ℝ) * x k := by
  obtain ⟨c, hc⟩ := Poles.constantTerm_int e.hd e.hθ e.hV e.hz
  let C (k : ℕ) := Poles.coeff n e.d (2 * N + 1) e.B e.w e.a (2 * k + 1)
  have hsum : (∑ k ∈ Finset.Icc 1 N \ I, (C k : ℝ) * x k) =
      ∑ k ∈ Finset.Icc 1 N, (C k : ℝ) * x k := by
    apply Finset.sum_subset Finset.sdiff_subset
    intro k hk hnot
    have hkI : k ∈ I := by
      by_contra h
      exact hnot (Finset.mem_sdiff.mpr ⟨hk, h⟩)
    have hzero : C k = 0 := e.coeff_eq_zero hkI
    rw [hzero, Rat.cast_zero, zero_mul]
  refine ⟨c, fun k => (C k).num, ?_⟩
  rw [e.expansion, hc, Rat.cast_intCast]
  apply congrArg (fun y : ℝ => (c : ℝ) + y)
  refine hsum.symm.trans (Finset.sum_congr rfl ?_)
  intro k hk
  have hkn := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).2
  have hi : 2 * k + 1 ∈ Finset.Icc 1 (2 * N + 1) :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_succ (Nat.mul_le_mul_left 2 hkn)⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, C k = (z : ℚ) := Poles.coeff_int e.w e.hV hi
  simp only [hz, Rat.cast_intCast, Rat.num_intCast]

end PolarExpansion

end OddZetaTwoThirds
