import Mathlib

/-! E05. Exact rational completion for the original, uncompressed form. -/
set_option autoImplicit false
noncomputable section
namespace URHFive

open Matrix

abbrev SQMat (m : ℕ) := Matrix (Fin m) (Fin m) ℚ

variable {m : ℕ}

def Strict (A : SQMat m) : Prop :=
  ∀ v : Fin m → ℚ, v ≠ 0 → 0 < dotProduct v (A *ᵥ v)

def cert (B Y Z U : SQMat m) (g : ℚ) : SQMat m :=
  B - Uᵀ * B * U - g⁻¹ • ((Z - Y * U)ᵀ * (Z - Y * U))

def optimal (B Y Z : SQMat m) (g : ℚ) : SQMat m :=
  (Y * Y + g • B)⁻¹ * (Y * Z)

private theorem sq_pair (X : SQMat m) (v w : Fin m → ℚ) :
    dotProduct v (Xᵀ *ᵥ w) = dotProduct (X *ᵥ v) w := by
  rw [dotProduct_transpose_mulVec, dotProduct_comm]

private theorem sq_symm (X : SQMat m) (hx : Xᵀ = X) (v w : Fin m → ℚ) :
    dotProduct v (X *ᵥ w) = dotProduct (X *ᵥ v) w := by
  simpa only [hx] using sq_pair X v w

private theorem sq_nonneg_vec (v : Fin m → ℚ) : 0 ≤ dotProduct v v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem sq_strict_nonneg (B : SQMat m) (hp : Strict B) (v : Fin m → ℚ) :
    0 ≤ dotProduct v (B *ᵥ v) := by
  by_cases hv : v = 0
  · simp only [hv, zero_dotProduct, le_refl]
  · exact (hp v hv).le

private theorem sq_shift (B K : SQMat m) (_hb : Bᵀ = B) (hk : Kᵀ = K)
    (hbk : B * K = 1) (hkb : K * B = 1) (w z : Fin m → ℚ) :
    dotProduct (K *ᵥ w - z) (B *ᵥ (K *ᵥ w - z)) =
      dotProduct w (K *ᵥ w) - 2 * dotProduct z w + dotProduct z (B *ᵥ z) := by
  have h1 : B *ᵥ (K *ᵥ w) = w := by rw [mulVec_mulVec, hbk, one_mulVec]
  have h2 : dotProduct (K *ᵥ w) (B *ᵥ z) = dotProduct z w := by
    rw [← sq_symm K hk, mulVec_mulVec, hkb, one_mulVec, dotProduct_comm]
  rw [mulVec_sub, h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2,
    dotProduct_comm (K *ᵥ w) w]
  ring

private theorem sq_euclidean (g : ℚ) (hg : 0 < g) (v w : Fin m → ℚ) :
    g * dotProduct (v - g⁻¹ • w) (v - g⁻¹ • w) =
      g * dotProduct v v - 2 * dotProduct v w + g⁻¹ * dotProduct w w := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm w v]
  field_simp <;> ring

private theorem sq_eval_cert (B Y Z U : SQMat m) (g : ℚ) (z : Fin m → ℚ) :
    dotProduct z (cert B Y Z U g *ᵥ z) =
      dotProduct z (B *ᵥ z) - dotProduct (U *ᵥ z) (B *ᵥ (U *ᵥ z)) -
        g⁻¹ * dotProduct ((Z - Y * U) *ᵥ z) ((Z - Y * U) *ᵥ z) := by
  unfold cert
  rw [sub_mulVec, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, sq_pair,
    ← mulVec_mulVec, sq_pair]

private theorem sq_eval_grid (K Y Z : SQMat m) (g : ℚ) (hy : Yᵀ = Y) (hz : Zᵀ = Z)
    (v : Fin m → ℚ) :
    dotProduct v ((g • (1 : SQMat m) + Y * K * Y - Z * K * Z) *ᵥ v) =
      g * dotProduct v v + dotProduct (Y *ᵥ v) (K *ᵥ (Y *ᵥ v)) -
        dotProduct (Z *ᵥ v) (K *ᵥ (Z *ᵥ v)) := by
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [sq_symm Y hy, sq_symm Z hz]

/-- Completing in both variables gives sufficiency and the converse with one identity. -/
theorem joint_square_completion (B K Y Z U : SQMat m) (g : ℚ)
    (hb : Bᵀ = B) (hk : Kᵀ = K) (hy : Yᵀ = Y) (hz : Zᵀ = Z)
    (hbk : B * K = 1) (hkb : K * B = 1) (hg : 0 < g) (v z : Fin m → ℚ) :
    dotProduct v ((g • (1 : SQMat m) + Y * K * Y - Z * K * Z) *ᵥ v) +
      dotProduct (K *ᵥ (Z *ᵥ v) - z) (B *ᵥ (K *ᵥ (Z *ᵥ v) - z)) =
    g * dotProduct (v - g⁻¹ • ((Z - Y * U) *ᵥ z)) (v - g⁻¹ • ((Z - Y * U) *ᵥ z)) +
      dotProduct (K *ᵥ (Y *ᵥ v) - U *ᵥ z) (B *ᵥ (K *ᵥ (Y *ᵥ v) - U *ᵥ z)) +
      dotProduct z (cert B Y Z U g *ᵥ z) := by
  have cross : dotProduct v ((Z - Y * U) *ᵥ z) =
      dotProduct z (Z *ᵥ v) - dotProduct (U *ᵥ z) (Y *ᵥ v) := by
    rw [sub_mulVec, ← mulVec_mulVec, dotProduct_sub, sq_symm Z hz, sq_symm Y hy,
      dotProduct_comm (Z *ᵥ v) z, dotProduct_comm (Y *ᵥ v) (U *ᵥ z)]
  rw [sq_eval_grid K Y Z g hy hz, sq_shift B K hb hk hbk hkb,
    sq_euclidean g hg, sq_shift B K hb hk hbk hkb, sq_eval_cert, cross]
  ring

theorem grid_square_completion (B K Y Z U : SQMat m) (g : ℚ)
    (hb : Bᵀ = B) (hk : Kᵀ = K) (hy : Yᵀ = Y) (hz : Zᵀ = Z)
    (hbk : B * K = 1) (hkb : K * B = 1) (hg : 0 < g) (v : Fin m → ℚ) :
    let z := K *ᵥ (Z *ᵥ v)
    dotProduct v ((g • (1 : SQMat m) + Y * K * Y - Z * K * Z) *ᵥ v) =
      g * dotProduct (v - g⁻¹ • ((Z - Y * U) *ᵥ z)) (v - g⁻¹ • ((Z - Y * U) *ᵥ z)) +
      dotProduct (K *ᵥ (Y *ᵥ v) - U *ᵥ z) (B *ᵥ (K *ᵥ (Y *ᵥ v) - U *ᵥ z)) +
      dotProduct z (cert B Y Z U g *ᵥ z) := by
  simpa only [sub_self, zero_dotProduct, add_zero] using
    joint_square_completion B K Y Z U g hb hk hy hz hbk hkb hg v (K *ᵥ (Z *ᵥ v))

theorem strict_of_cert (B K Y Z U : SQMat m) (g : ℚ)
    (hb : Bᵀ = B) (hk : Kᵀ = K) (hy : Yᵀ = Y) (hz : Zᵀ = Z)
    (hbk : B * K = 1) (hkb : K * B = 1) (hg : 0 < g) (hp : Strict B)
    (hc : Strict (cert B Y Z U g)) :
    Strict (g • (1 : SQMat m) + Y * K * Y - Z * K * Z) := by
  intro v hv
  have h := grid_square_completion B K Y Z U g hb hk hy hz hbk hkb hg v
  dsimp only at h
  rw [h]
  by_cases h0 : K *ᵥ (Z *ᵥ v) = 0
  · rw [h0, mulVec_zero, smul_zero, sub_zero, zero_dotProduct, add_zero]
    have hpos : 0 < dotProduct v v := by
      unfold dotProduct
      obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! hzero
        exact hv (funext hzero)
      exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ _, by simpa only [pow_two] using sq_pos_of_ne_zero hi⟩
    exact add_pos_of_pos_of_nonneg (mul_pos hg hpos) (sq_strict_nonneg B hp _)
  · exact add_pos_of_nonneg_of_pos (add_nonneg
      (mul_nonneg hg.le (sq_nonneg_vec _)) (sq_strict_nonneg B hp _)) (hc _ h0)

private theorem sq_isUnit (A : SQMat m) (ha : Strict A) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  by_contra hvw
  have hp := ha (v - w) (sub_ne_zero.mpr hvw)
  rw [mulVec_sub, h, sub_self, dotProduct_zero] at hp
  exact (lt_irrefl _ hp)

theorem optimal_normal (B Y Z : SQMat m) (g : ℚ)
    (hy : Yᵀ = Y) (hg : 0 < g) (hp : Strict B) :
    Y * (Z - Y * optimal B Y Z g) = g • (B * optimal B Y Z g) := by
  have ha : Strict (Y * Y + g • B) := by
    intro v hv
    rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, sq_symm Y hy]
    exact add_pos_of_nonneg_of_pos (sq_nonneg_vec _) (mul_pos hg (hp v hv))
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (sq_isUnit _ ha)
  have he : (Y * Y + g • B) * optimal B Y Z g = Y * Z :=
    Matrix.mul_nonsing_inv_cancel_left _ _ hd
  rw [add_mul, smul_mul_assoc, Matrix.mul_assoc] at he
  rw [mul_sub, ← he]
  exact add_sub_cancel_left _ _

theorem strict_iff_optimal (B K Y Z : SQMat m) (g : ℚ)
    (hb : Bᵀ = B) (hk : Kᵀ = K) (hy : Yᵀ = Y) (hz : Zᵀ = Z)
    (hbk : B * K = 1) (hkb : K * B = 1) (hg : 0 < g) (hp : Strict B) :
    Strict (g • (1 : SQMat m) + Y * K * Y - Z * K * Z) ↔
      Strict (cert B Y Z (optimal B Y Z g) g) := by
  refine ⟨?_, strict_of_cert B K Y Z _ g hb hk hy hz hbk hkb hg hp⟩
  intro hA z hz0
  let U := optimal B Y Z g
  let v := g⁻¹ • ((Z - Y * U) *ᵥ z)
  have he : Y * (Z - Y * U) = g • (B * U) := optimal_normal B Y Z g hy hg hp
  have hv : K *ᵥ (Y *ᵥ v) = U *ᵥ z := by
    unfold v
    rw [mulVec_smul, mulVec_mulVec, he, smul_mulVec, inv_smul_smul₀ hg.ne',
      mulVec_mulVec, ← Matrix.mul_assoc, hkb, one_mul]
  have h := joint_square_completion B K Y Z U g hb hk hy hz hbk hkb hg v z
  have hv' : v - g⁻¹ • ((Z - Y * U) *ᵥ z) = 0 := sub_self _
  simp only [hv', hv, sub_self, zero_dotProduct, mul_zero, zero_add] at h
  change 0 < dotProduct z (cert B Y Z U g *ᵥ z)
  rw [← h]
  by_cases hv0 : v = 0
  · simpa only [hv0, zero_dotProduct, mulVec_zero, zero_sub, mulVec_neg,
      neg_dotProduct, dotProduct_neg, neg_neg, zero_add] using hp z hz0
  · exact add_pos_of_pos_of_nonneg (hA v hv0) (sq_strict_nonneg B hp _)

theorem strict_iff_cert (B K Y Z : SQMat m) (g : ℚ)
    (hb : Bᵀ = B) (hk : Kᵀ = K) (hy : Yᵀ = Y) (hz : Zᵀ = Z)
    (hbk : B * K = 1) (hkb : K * B = 1) (hg : 0 < g) (hp : Strict B) :
    Strict (g • (1 : SQMat m) + Y * K * Y - Z * K * Z) ↔
      ∃ U, Strict (cert B Y Z U g) := by
  constructor
  · intro h
    exact ⟨optimal B Y Z g, (strict_iff_optimal B K Y Z g hb hk hy hz hbk hkb hg hp).mp h⟩
  · rintro ⟨U,hu⟩
    exact strict_of_cert B K Y Z U g hb hk hy hz hbk hkb hg hp hu

end URHFive
end

#print axioms URHFive.grid_square_completion
#print axioms URHFive.strict_iff_optimal
#print axioms URHFive.strict_iff_cert
