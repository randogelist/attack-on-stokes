import FRONTIER10B.Spine.C10Gram
import FRONTIER10B.Spine.C10Approx

/-! A single spectral decomposition resolves all m samples, allowing repeated
and zero eigenvalues. The real Gram matrix uses the unscaled grid. -/
set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C10
open Matrix
open scoped Matrix

private abbrev Sq (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
variable {m : ℕ}

private def rate (i : Fin m) : ℝ := 11/2 + (i.val : ℝ)

private theorem gram_rate (f : ℕ → ℚ) (i j : Fin m) :
    (rate i + rate j) * (entry f i.val j.val : ℝ) = (f i.val : ℝ) + (f j.val : ℝ) := by
  unfold rate entry
  push_cast
  have hden : 0 < (11 : ℝ) + (i.val : ℝ) + (j.val : ℝ) := by positivity
  rw [← mul_div_assoc, div_eq_iff hden.ne']
  ring

private theorem skew_system (f : ℕ → ℚ) (V : Sq m) (hv : IsUnit V)
    (hg : ∀ i j, (Vᵀ * V) i j = (entry f i.val j.val : ℝ)) :
    ∃ (A : Sq m) (w : Fin m → ℝ), Aᵀ = -A ∧
      ∀ i k, (A * V) k i + rate i * V k i = w k := by
  have hd := (Matrix.isUnit_iff_isUnit_det V).mp hv
  have ht : IsUnit Vᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact hd)
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ht (fun i => (f i.val : ℝ))
  let B : Sq m := Matrix.of fun k i => w k - rate i * V k i
  let A := B * V⁻¹
  have hav : A * V = B := Matrix.nonsing_inv_mul_cancel_right V B hd
  have he (i j : Fin m) : (Vᵀ * B) i j = (f i.val : ℝ) - rate j * (Vᵀ * V) i j := by
    have hh : ∑ k, Vᵀ i k * w k = (f i.val : ℝ) := congrFun hw i
    rw [← hh, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [B, Matrix.of_apply]
    ring
  have hs : (Vᵀ * B)ᵀ = -(Vᵀ * B) := by
    ext i j
    rw [transpose_apply, neg_apply, he, he, hg, hg]
    have hentry : entry f j.val i.val = entry f i.val j.val := by
      unfold entry
      rw [add_comm (f j.val), add_right_comm (11 : ℚ)]
    rw [hentry]
    linarith only [gram_rate f i j]
  have hskew : Aᵀ = -A := by
    rw [← hav] at hs
    apply ht.mul_left_cancel
    apply hv.mul_right_cancel
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_neg, Matrix.neg_mul] using hs
  refine ⟨A, w, hskew, ?_⟩
  intro i k
  rw [hav]
  simp only [B, Matrix.of_apply, sub_add_cancel]

private theorem orthogonal_spectrum (A : Sq m) :
    ∃ (U : Sq m) (d : Fin m → ℝ), Uᵀ * U = 1 ∧
      Uᵀ * (A * Aᵀ) * U = diagonal d ∧ ∀ j, 0 ≤ d j := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose A
  let h := hp.isHermitian
  let U : Sq m := h.eigenvectorUnitary
  have starU : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨U, h.eigenvalues, ?_, ?_, fun j => hp.eigenvalues_nonneg j⟩
  · rw [← starU]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · have hd := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    change star U * (A * Aᴴ) * U = diagonal h.eigenvalues at hd
    rw [starU] at hd
    calc
      _ = Uᵀ * (A * Aᴴ) * U := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = _ := hd

/-- With orthogonal rows of squared lengths d, the inverse uses only
a transpose and scalar divisions. Taking one diagonal entry gives the norm. -/
private theorem resolve_norm (L V : Sq m) (d : Fin m → ℝ)
    (h : L * Lᵀ = diagonal d) (hd : ∀ j, 0 < d j) (i : Fin m) :
    (Vᵀ * V) i i = ∑ j, (L * V) j i ^ 2 / d j := by
  let D : Sq m := diagonal fun j => (d j)⁻¹
  have inv : Lᵀ * (D * L) = 1 := by
    apply mul_eq_one_comm.mpr
    rw [Matrix.mul_assoc, h]
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    have h1 (j : Fin m) : (d j)⁻¹ * d j = 1 := inv_mul_cancel₀ (hd j).ne'
    simp only [h1, Matrix.diagonal_one]
  have hv : (L * V)ᵀ * (D * (L * V)) = Vᵀ * V := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc D L V,
      Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc Lᵀ, inv, Matrix.one_mul]
  rw [← hv, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold D
  rw [Matrix.transpose_apply, Matrix.diagonal_mul, div_eq_mul_inv]
  ring

private theorem normal_matrix (A U : Sq m) (d : Fin m → ℝ)
    (ha : Aᵀ = -A) (hu : Uᵀ * U = 1) (hd : Uᵀ * (A * Aᵀ) * U = diagonal d)
    (y : ℝ) :
    let L := Uᵀ * (A + y • (1 : Sq m))
    L * Lᵀ = diagonal (fun j => d j + y^2) := by
  let P := A + y • (1 : Sq m)
  have he : P * Pᵀ = A * Aᵀ + y^2 • (1 : Sq m) := by
    simp only [P, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, smul_add, smul_smul, ha, smul_neg, pow_two]
    abel
  change (Uᵀ * P) * (Uᵀ * P)ᵀ = _
  calc
    _ = Uᵀ * (P * Pᵀ) * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [he, Matrix.mul_add, Matrix.add_mul, hd, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, hu, Matrix.smul_one_eq_diagonal,
        Matrix.diagonal_add]

private def scale : ℝ := 11/2

private theorem normalize_atom (y a d : ℝ) (hy : 0 < y) (hd : 0 ≤ d) :
    scale * y * (a^2 / (d + (scale*y)^2)) =
      (scale * a^2 / (scale^2 + d)) *
        (y / (1 + (y^2 - 1) * (scale^2 / (scale^2 + d)))) := by
  have hs : 0 < scale := by norm_num [scale]
  have ht : 0 < scale^2 + d := by positivity
  have hr : 1 + (y^2 - 1) * (scale^2 / (scale^2 + d)) =
      (d + (scale*y)^2) / (scale^2 + d) := by
    field_simp <;> ring
  rw [hr]
  field_simp <;> ring

/-- Rational strict positivity suffices. No assumed realization theorem,
extra analytic condition or nonsingularity of the skew matrix is needed. -/
theorem real_rep_of_strict {f : ℕ → ℚ}
    (hp : ∀ v : Fin m → ℚ, v ≠ 0 → 0 < pairing f v) : RealRep m f := by
  obtain ⟨V,hv,hg⟩ := real_gram f hp
  obtain ⟨A,w,ha,hw⟩ := skew_system f V hv hg
  obtain ⟨U,d,hu,hd,hpos⟩ := orthogonal_spectrum A
  let b (j : Fin m) := ∑ k, Uᵀ j k * w k
  have hs : 0 < scale := by norm_num [scale]
  refine ⟨fun j => scale^2 / (scale^2 + d j),
    fun j => scale * b j ^ 2 / (scale^2 + d j), ?_, ?_⟩
  · intro j
    have hj := hpos j
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith), by positivity⟩
  intro i
  have hi : 0 < rate i := by unfold rate; positivity
  let L := Uᵀ * (A + rate i • (1 : Sq m))
  have hl (j : Fin m) : (L * V) j i = b j := by
    unfold L b
    rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hw]
  have hnorm := resolve_norm L V (fun j => d j + rate i ^ 2)
    (normal_matrix A U d ha hu hd (rate i))
    (fun j => add_pos_of_nonneg_of_pos (hpos j) (pow_pos hi 2)) i
  have hrate : rate i = scale * (x i.val : ℝ) := by
    unfold rate scale x
    push_cast
    ring
  have hx : 0 < (x i.val : ℝ) := by
    have h : (1 : ℝ) ≤ x i.val := by exact_mod_cast one_le_x i.val
    linarith
  calc
    _ = rate i * (Vᵀ * V) i i := by
      rw [hg]
      linarith only [gram_rate f i i]
    _ = _ := by
      rw [hnorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hl, hrate]
      exact normalize_atom _ _ _ hx (hpos j)

end FRONTIER10B.C10
end
