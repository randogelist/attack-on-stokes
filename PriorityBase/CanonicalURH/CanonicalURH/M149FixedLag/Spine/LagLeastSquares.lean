import Mathlib

/-! The finite real minimum in (607) and its inverse formula (616).
The proof allows an arbitrary real square matrix of lags and positive weight. -/

set_option autoImplicit false
noncomputable section

namespace UniversalRHTransfer.FixedLag

variable {ι : Type} [Fintype ι]

def objective (c : ℝ) (L : Matrix ι ι ℝ) (v p : ι → ℝ) : ℝ :=
  dotProduct p p + dotProduct (v + L.mulVec p) (v + L.mulVec p) / c

theorem objective_nonneg (c : ℝ) (L : Matrix ι ι ℝ) (v p : ι → ℝ) (hc : 0 ≤ c) :
    0 ≤ objective c L v p := by
  have hs (x : ι → ℝ) : 0 ≤ dotProduct x x := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_nonneg (hs p) (div_nonneg (hs _) hc)

variable [DecidableEq ι]

def gram (c : ℝ) (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  c • (1 : Matrix ι ι ℝ) + L * L.transpose

theorem gram_posDef (c : ℝ) (L : Matrix ι ι ℝ) (hc : 0 < c) :
    (gram c L).PosDef := by
  have hI : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have ht : L.conjTranspose = L.transpose := by
    ext i j
    simp
  have hL := Matrix.posSemidef_self_mul_conjTranspose L
  rw [ht] at hL
  exact (hI.smul hc).add_posSemidef hL

theorem gram_det_pos (c : ℝ) (L : Matrix ι ι ℝ) (hc : 0 < c) :
    0 < (gram c L).det :=
  (gram_posDef c L hc).det_pos

theorem gram_solve (c : ℝ) (L : Matrix ι ι ℝ) (v : ι → ℝ) (hc : 0 < c) :
    (gram c L).mulVec (((gram c L)⁻¹).mulVec v) = v := by
  have hu : IsUnit (gram c L).det :=
    isUnit_iff_ne_zero.mpr (gram_det_pos c L hc).ne'
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Completing the square at the minimizer gives the exact excess cost. -/
theorem objective_shift (c : ℝ) (L : Matrix ι ι ℝ) (v y d : ι → ℝ) (hc : 0 < c)
    (hy : (gram c L).mulVec y = v) :
    objective c L v (d - L.transpose.mulVec y) =
      dotProduct v y + objective c L 0 d := by
  rw [gram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec] at hy
  let w := L.transpose.mulVec y
  change c • y + L.mulVec w = v at hy
  have hadj (x : ι → ℝ) : dotProduct y (L.mulVec x) = dotProduct x w :=
    (Matrix.dotProduct_transpose_mulVec L x y).symm
  have hv : dotProduct v y = c * dotProduct y y + dotProduct w w := by
    rw [← hy, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (L.mulVec w) y, hadj w]
  have hr : v + L.mulVec (d - w) = c • y + L.mulVec d := by
    rw [Matrix.mulVec_sub, ← hy]
    abel
  change objective c L v (d - w) = _
  unfold objective
  rw [hr, hv, zero_add]
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm w d,
    dotProduct_comm (L.mulVec d) y, hadj d]
  field_simp [hc.ne']
  <;> ring

theorem objective_min (c : ℝ) (L : Matrix ι ι ℝ) (v y : ι → ℝ) (hc : 0 < c)
    (hy : (gram c L).mulVec y = v) :
    objective c L v (-(L.transpose.mulVec y)) = dotProduct v y ∧
      ∀ p : ι → ℝ, dotProduct v y ≤ objective c L v p := by
  constructor
  · have h0 : objective c L 0 0 = 0 := by simp [objective]
    simpa only [zero_sub, h0, add_zero] using objective_shift c L v y 0 hc hy
  · intro p
    have h := objective_shift c L v y (p + L.transpose.mulVec y) hc hy
    rw [add_sub_cancel_right] at h
    rw [h]
    exact le_add_of_nonneg_right (objective_nonneg c L 0 _ hc.le)

end UniversalRHTransfer.FixedLag
end
