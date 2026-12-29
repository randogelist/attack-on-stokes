import CanonicalURH.M149FixedLag.Spine.LagSolve

/-! Quadratic comparison (619). No inverse is needed in the statement of the test. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.FixedLag
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def quad (c : ℝ) (L : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  c * dotProduct x x + dotProduct (L.transpose.mulVec x) (L.transpose.mulVec x)

theorem quad_nonneg (c : ℝ) (L : Matrix ι ι ℝ) (hc : 0 < c) (x : ι → ℝ) :
    0 ≤ quad c L x := by
  have hn (v : ι → ℝ) : 0 ≤ dotProduct v v :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact add_nonneg (mul_nonneg hc.le (hn _)) (hn _)

theorem quad_pos (c : ℝ) (L : Matrix ι ι ℝ) (hc : 0 < c) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < quad c L x := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hn
    apply hx
    funext j
    exact Classical.byContradiction fun hj => hn ⟨j,hj⟩
  obtain ⟨i,hi⟩ := hex
  have hp : 0 < dotProduct x x := by
    unfold dotProduct
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg (x k))
      ⟨i, Finset.mem_univ _, by simpa only [pow_two] using sq_pos_of_ne_zero hi⟩
  exact add_pos_of_pos_of_nonneg (mul_pos hc hp)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem gram_pair (c : ℝ) (L : Matrix ι ι ℝ) (x y : ι → ℝ) :
    dotProduct ((gram c L).mulVec y) x =
      c * dotProduct y x + dotProduct (L.transpose.mulVec y) (L.transpose.mulVec x) := by
  rw [gram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (L.mulVec (L.transpose.mulVec y)) x,
    Matrix.dotProduct_transpose_mulVec L (L.transpose.mulVec y) x]

theorem gram_quad (c : ℝ) (L : Matrix ι ι ℝ) (v y : ι → ℝ)
    (hy : (gram c L).mulVec y = v) : quad c L y = dotProduct v y := by
  unfold quad
  rw [← hy, gram_pair]

theorem correlation_bound (c : ℝ) (L : Matrix ι ι ℝ) (v y : ι → ℝ)
    (hc : 0 < c) (hy : (gram c L).mulVec y = v) (x : ι → ℝ) (hx : x ≠ 0) :
    dotProduct v x ^ 2 ≤ dotProduct v y * quad c L x := by
  have hq := quad_pos c L hc x hx
  have hform (u t : ℝ) :
      quad c L (u • y - t • x) =
        u^2 * dotProduct v y - 2*u*t * dotProduct v x + t^2 * quad c L x := by
    rw [← hy, gram_pair, gram_pair]
    simp only [quad, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x y, dotProduct_comm (L.transpose.mulVec x) (L.transpose.mulVec y)]
    ring
  have hn := quad_nonneg c L hc (quad c L x • y - dotProduct v x • x)
  rw [hform] at hn
  apply (mul_le_mul_iff_right₀ hq).mp
  linarith only [hn]

theorem correlation_iff (c : ℝ) (L : Matrix ι ι ℝ) (v y : ι → ℝ)
    (hc : 0 < c) (hy : (gram c L).mulVec y = v) (l : ℝ) (hl : 0 ≤ l) :
    l * dotProduct v y < 1 ↔ ∀ x : ι → ℝ, x ≠ 0 →
      l * dotProduct v x ^ 2 < quad c L x := by
  constructor
  · intro h x hx
    have hu := mul_le_mul_of_nonneg_left (correlation_bound c L v y hc hy x hx) hl
    have ht := mul_lt_mul_of_pos_right h (quad_pos c L hc x hx)
    rw [mul_assoc, one_mul] at ht
    exact hu.trans_lt ht
  · intro h
    by_cases hz : y = 0
    · simp [hz]
    have hp := quad_pos c L hc y hz
    have ht := h y hz
    rw [gram_quad c L v y hy] at hp ht
    have hm : l * dotProduct v y * dotProduct v y < 1 * dotProduct v y := by
      simpa only [one_mul, mul_assoc, pow_two] using ht
    exact lt_of_mul_lt_mul_right hm hp.le

def Comparison619 (a : ArrayRow) (n : ℕ) : Prop :=
  let d := pack (a n) n
  ∀ x : Fin n → ℝ, x ≠ 0 →
    (ell n : ℝ) * dotProduct d.wreal x ^ 2 < quad (d.penalty : ℝ) d.Treal x

theorem determinant_iff_619 (a : ArrayRow) (n : ℕ) (hv : valid a n) :
    0 < D617 a n ↔ Comparison619 a n := by
  let d := pack (a n) n
  have hc : 0 < d.penalty := penalty_pos hv
  have he := d.solve hc
  rw [d.cast_K] at he
  change 0 < d.determinant (ell n) ↔ _
  rw [d.determinant_pos_iff _ hc, (d.normal_min hc).1]
  exact correlation_iff (d.penalty : ℝ) d.Treal d.wreal d.y
    (by exact_mod_cast hc) he (ell n : ℝ) (Nat.cast_nonneg _)

end UniversalRHTransfer.FixedLag
end
