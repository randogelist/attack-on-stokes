import RHRedPrimeRootDisc.Spine.Partial

/-! Finite Dirichlet sums on half-open intervals. -/

noncomputable section
namespace RHRedPrimeRootDisc

open Filter Finset
open scoped Topology

def piece (a : ℕ → ℝ) (x y : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (a n : ℂ) / (n : ℂ) ^ (1 + z)

theorem piece_add (a : ℕ → ℝ) {x y u : ℝ} (h : x ≤ y) (k : y ≤ u) (z : ℂ) :
    piece a x y z + piece a y u z = piece a x u z := by
  unfold piece
  exact sum_Ioc_consecutive (fun n : ℕ => (a n : ℂ) / (n : ℂ) ^ (1 + z))
    (Nat.floor_mono h) (Nat.floor_mono k)

/-- All bases in the sum are positive integers, so complex powers in the
denominator are nonzero and differentiable at every exponent. -/
theorem piece_diff (a : ℕ → ℝ) (x y : ℝ) (z : ℂ) :
    DifferentiableAt ℂ (piece a x y) z := by
  unfold piece
  refine DifferentiableAt.fun_sum (u := Ioc ⌊x⌋₊ ⌊y⌋₊)
    (A := fun n : ℕ => fun w : ℂ => (a n : ℂ) / (n : ℂ) ^ (1 + w)) ?_
  intro n hn
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 + w) z := by fun_prop
  have hnum : DifferentiableAt ℂ (fun _ : ℂ => (a n : ℂ)) z := by fun_prop
  exact hnum.div (hd.const_cpow (Or.inl hn')) (Complex.cpow_ne_zero_iff.mpr (Or.inl hn'))

theorem piece_norm {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (x y : ℝ) (z : ℂ) :
    ‖piece a x y z‖ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, a n * (n : ℝ) ^ (-1 - z.re) := by
  unfold piece
  refine (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun n hn => le_of_eq ?_
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
  rw [norm_div, Complex.norm_of_nonneg (ha n), Complex.norm_natCast_cpow_of_pos hn0,
    Complex.add_re, Complex.one_re, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n),
    show -(1 + z.re) = -1 - z.re by ring]

theorem piece_tendsto {a : ℕ → ℝ} (h0 : a 0 = 0) {z v : ℂ}
    (h : HasSum (fun n : ℕ => (a n : ℂ) / (n : ℂ) ^ (1 + z)) v) :
    Tendsto (fun n : ℕ => piece a 0 (n : ℝ) z) atTop (𝓝 v) := by
  have ht := (tendsto_add_atTop_iff_nat 1).mpr h.tendsto_sum_nat
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have he : range (n + 1) = insert 0 (Ioc 0 n) := by
    ext j
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  change (∑ i ∈ range (n + 1), (a i : ℂ) / (i : ℂ) ^ (1 + z)) = piece a 0 (n : ℝ) z
  rw [he, sum_insert (by simp : (0 : ℕ) ∉ Ioc 0 n), h0, Complex.ofReal_zero,
    zero_div, zero_add, piece, Nat.floor_zero, Nat.floor_natCast]

end RHRedPrimeRootDisc
