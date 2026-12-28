import Strips
import SourceCell

noncomputable section
namespace Peng.Ramps
open Finset
variable {g p : ℕ → ℝ} {M N : ℕ}

lemma width_sum (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    {j i : Pair} (hj : j ∈ cells N) (hi : i ∈ cells M) (s : ℝ) :
    (∑ n ∈ range M, width g p j i n s) =
      corners (fun x y => ramp (s-x-y))
        (X g p j.1 i.1) (X g p j.1 (i.1+1)) (X g p j.2 i.2) (X g p j.2 (i.2+1)) := by
  have hj1 := mem_range.mp (mem_product.mp hj).1
  have hj2 := mem_range.mp (mem_product.mp hj).2
  have hi1 := mem_range.mp (mem_product.mp hi).1
  have hi2 := mem_range.mp (mem_product.mp hi).2
  have hs {a b : ℕ} (h : a < N) (h' : b < M) :
      0 ≤ affine (g a / p b) (quantileOffset g p a b) (X g p a b) ∧
      affine (g a / p b) (quantileOffset g p a b) (X g p a (b+1)) ≤ M := by
    have hu := quantile_affine (hg a h) (hp b h')
    rw [hu.1,hu.2]
    exact ⟨(Nat.cast_nonneg _).trans (X_bounds ..).1,(X_bounds ..).2.trans
      (by exact_mod_cast h' : (b:ℝ) + 1 ≤ M)⟩
  have h1 := hs hj1 hi1
  have h2 := hs hj2 hi2
  refine (sum_slice (div_pos (hg _ hj1) (hp _ hi1)) (div_pos (hg _ hj2) (hp _ hi2))
    h1.1 h1.2 h2.1 h2.2 s).trans ?_
  exact sourceSlice (X_mono (hg _ hj1) hp (Nat.le_succ _) hi1)
    (X_mono (hg _ hj2) hp (Nat.le_succ _) hi2) s

lemma source_eq (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    (hg1 : ∑ j ∈ range N, g j = 1) (hp1 : ∑ i ∈ range M, p i = 1)
    (k : ℕ) (j : Pair) (hj : j ∈ cells N) :
    (∑ i ∈ cells M, ∑ n ∈ range M, strips g p k j i n) =
      if j.1+j.2 = k ∨ j.1+j.2+1 = k then (1:ℝ)/2 else 0 := by
  have hj1 := mem_range.mp (mem_product.mp hj).1
  have hj2 := mem_range.mp (mem_product.mp hj).2
  unfold strips
  rw [combine _ _ (width g p j) (width_ct g p j), ← sourceCell]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [sum_congr rfl (fun i hi => width_sum hg hp hj hi s)]
  unfold cells
  rw [sum_product]
  exact (sum_corners (fun x y => ramp (s-x-y)) (X g p j.1) (X g p j.2) M M).trans
    (by rw [X_zero p hg hj1, X_zero p hg hj2, X_end hg hj1 hg1 hp1, X_end hg hj2 hg1 hp1])

end Peng.Ramps
