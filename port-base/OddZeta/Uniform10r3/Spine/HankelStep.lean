import OddZeta.Uniform10r3.Spine.Padding

/-! Movement along a fixed Hankel antidiagonal. With a nontrivial right
kernel, losing one row and gaining one column cannot increase the rank. -/

noncomputable section
namespace UniformOddZeta

def rectH (m : ℕ → ℝ) (a b : ℕ) : Matrix (Fin (a + 1)) (Fin (b + 1)) ℝ :=
  Matrix.of fun i j => m (i.val + j.val)

theorem rect_nullity (m : ℕ → ℝ) (a b : ℕ) :
    (rectH m a b).rank + Module.finrank ℝ (LinearMap.ker (rectH m a b).mulVecLin) =
      b + 1 := by
  change Module.finrank ℝ (LinearMap.range (rectH m a b).mulVecLin) +
    Module.finrank ℝ (LinearMap.ker (rectH m a b).mulVecLin) = b + 1
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_fin]

theorem rect_kernel_iff (m : ℕ → ℝ) (a b : ℕ) (x : Fin (b + 1) → ℝ) :
    x ∈ LinearMap.ker (rectH m a b).mulVecLin ↔
      ∀ i : Fin (a + 1), (∑ j : Fin (b + 1), m (i.val + j.val) * x j) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  rfl

theorem rect_kernel_tail (m : ℕ → ℝ) (a b : ℕ) (x : Fin (b + 1) → ℝ)
    (hx : x ∈ LinearMap.ker (rectH m (a + 1) b).mulVecLin) :
    tailPad b x ∈ LinearMap.ker (rectH m a (b + 1)).mulVecLin := by
  apply (rect_kernel_iff m a (b + 1) _).mpr
  intro i
  rw [Fin.sum_univ_castSucc]
  simp only [tailPad_castSucc, tailPad_last, mul_zero, add_zero]
  exact (rect_kernel_iff m (a + 1) b x).mp hx i.castSucc

theorem rect_kernel_head (m : ℕ → ℝ) (a b : ℕ) (x : Fin (b + 1) → ℝ)
    (hx : x ∈ LinearMap.ker (rectH m (a + 1) b).mulVecLin) :
    (Fin.cons (0 : ℝ) x : Fin (b + 2) → ℝ) ∈
      LinearMap.ker (rectH m a (b + 1)).mulVecLin := by
  apply (rect_kernel_iff m a (b + 1) _).mpr
  intro i
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
  refine Eq.trans ?_ ((rect_kernel_iff m (a + 1) b x).mp hx i.succ)
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [show i.val + j.succ.val = i.succ.val + j.val by
    change i.val + (j.val + 1) = (i.val + 1) + j.val
    omega]

theorem hankel_step (m : ℕ → ℝ) (a b : ℕ) (h : (rectH m (a + 1) b).rank ≤ b) :
    (rectH m a (b + 1)).rank ≤ (rectH m (a + 1) b).rank := by
  have hn := rect_nullity m (a + 1) b
  have hn' := rect_nullity m a (b + 1)
  have hk : 0 < Module.finrank ℝ (LinearMap.ker (rectH m (a + 1) b).mulVecLin) := by
    omega
  have hg : Module.finrank ℝ (LinearMap.ker (rectH m (a + 1) b).mulVecLin) <
      Module.finrank ℝ (LinearMap.ker (rectH m a (b + 1)).mulVecLin) :=
    kernel_growth b (LinearMap.ker (rectH m (a + 1) b).mulVecLin)
      (LinearMap.ker (rectH m a (b + 1)).mulVecLin) hk
      (rect_kernel_tail m a b) (rect_kernel_head m a b)
  omega

end UniformOddZeta
