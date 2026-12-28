import Polar
import RowReserve
import Shell

/-! Exact factor two, without any numerical certificate assumptions. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606

/-- The factor 2 for nonincreasing critical amplitudes, including
arbitrarily long truncated sequences with x_n = n^(-5/3). -/
theorem critical_monotone (N : ℕ) (x : ℕ → ℝ)
    (cut : ∀ i, N < i → x i = 0)
    (decr : ∀ n : ℕ, 1 ≤ n → n ≤ N →
       ((n+1:ℕ):ℝ) ^ (5/3:ℝ) * x (n+1) ≤ (n:ℝ) ^ (5/3:ℝ) * x n) :
    C N x ≤ 2 * A N x * E3 N x :=
  monotone_of_checks shell row cut decr

theorem mix_ordered_lower {N k l m : ℕ} (h1 : 1 ≤ k) (hk : k ≤ N)
    (hl : k ≤ l) (hm : l ≤ m) : 9/20 ≤ mix N k l m := by
  have x := tri_le N hl (hl.trans hm)
  have y := tri_le N (hl.trans hm) hl
  rw [min_eq_left hm] at x
  rw [min_eq_right hm] at y
  have z := tri_small N hl (hl.trans hm)
  unfold mix
  rw [ed_eq _ _ hm, ed_eq _ _ (hl.trans hm), ed_eq _ _ hl]
  linarith only [x,y,z,reserve shell h1 hk,rect_mono N (hl.trans hm) k]

end Peng.Critical
