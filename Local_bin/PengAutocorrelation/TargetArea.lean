import Strips
noncomputable section
namespace Peng.Ramps
open Finset

lemma reverse_cell (i j n : ℕ) :
    corners (binKernel (-(n:ℝ)-1)) i (i+1) j (j+1) = halfCell j i n := by
  have he := unit_bin i j (-(n:ℤ)-1)
  push_cast at he
  rw [he,halfCell]
  split <;> split <;> first | rfl | omega

variable {g p : ℕ → ℝ} {M N : ℕ}

lemma target_eq (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    (hg1 : ∑ j ∈ range N, g j = 1) (hp1 : ∑ i ∈ range M, p i = 1)
    (i : Pair) (hi : i ∈ cells M) (n : ℕ) :
    (∑ k ∈ range (2*N), ∑ j ∈ cells N,
      strips g p k j i n * slope g p j.1 i.1 * slope g p j.2 i.2) =
      halfCell i.1 i.2 n + halfCell i.2 i.1 n := by
  have hi1 := mem_range.mp (mem_product.mp hi).1
  have hi2 := mem_range.mp (mem_product.mp hi).2
  let c (r : ℝ) (j : Pair) := corners (binKernel r)
    (Y g p i.1 j.1) (Y g p i.1 (j.1+1)) (Y g p i.2 j.2) (Y g p i.2 (j.2+1))
  have hs (r : ℝ) : ∑ j ∈ cells N, c r j =
      corners (binKernel r) i.1 (i.1+1) i.2 (i.2+1) := by
    unfold cells c Y
    rw [sum_product]
    exact (sum_corners (binKernel r) (X p g i.1) (X p g i.2) N N).trans
      (by rw [X_zero g hp hi1, X_zero g hp hi2, X_end hp hi1 hp1 hg1, X_end hp hi2 hp1 hg1])
  rw [sum_comm]
  calc
    _ = ∑ j ∈ cells N, (c n j + c (-(n:ℝ)-1) j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_mul,← sum_mul,strips_join]
      unfold c
      rw [← line_integral hg hp hj hi, ← line_integral hg hp hj hi]
      ring
    _ = _ := by rw [sum_add_distrib,hs,hs,reverse_cell,halfCell_eq i.1]

end Peng.Ramps
