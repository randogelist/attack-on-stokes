import URHFive.Spine.Grid
import URHFive.Spine.Squares
import URHConditional.Spine.S01.Spine.Forms

/-! E05 specialized to the frozen grid. The two directions hold for
every Code at every positive size, with no row-size or cofinality input. -/
set_option autoImplicit false
noncomputable section
namespace URHFive
open URHConditional Matrix

def gain (m : ℕ) : ℚ := 2 * ((m : ℚ)⁻¹)^2
def Yc (c : Code) (m : ℕ) : SQMat m := diagonal (samples c m) + 1
def Zc (c : Code) (m : ℕ) : SQMat m := diagonal (samples c m) - 1

theorem Yc_symm (c : Code) (m : ℕ) : (Yc c m)ᵀ = Yc c m := by
  simp only [Yc, transpose_add, diagonal_transpose, transpose_one]

theorem Zc_symm (c : Code) (m : ℕ) : (Zc c m)ᵀ = Zc c m := by
  simp only [Zc, transpose_sub, diagonal_transpose, transpose_one]

theorem gain_pos {m : ℕ} (hm : 0 < m) : 0 < gain m := by
  unfold gain
  positivity

theorem twice_frozen (c : Code) (m : ℕ) :
    gain m • (1 : SQMat m) + Yc c m * K 11 m * Yc c m -
      Zc c m * K 11 m * Zc c m = frozen c m + frozen c m := by
  rw [frozen_decomposition]
  unfold gain Yc Zc
  rw [two_mul, add_smul]
  noncomm_ring

theorem dot_frozen (c : Code) (m : ℕ) (v : Fin m → ℚ) :
    dotProduct v (frozen c m *ᵥ v) = S01Core.form c m v := by
  change (∑ i : Fin m, v i * ∑ j : Fin m, grid c m i.val j.val * v j) = _
  simp only [S01Core.form, Finset.mul_sum, mul_assoc]

theorem pass_iff_twice (c : Code) (m : ℕ) (hm : 0 < m) :
    Pass c m ↔ Strict (gain m • (1 : SQMat m) + Yc c m * K 11 m * Yc c m -
      Zc c m * K 11 m * Zc c m) := by
  rw [S01Core.pass_iff_strict, twice_frozen]
  constructor
  · intro h v hv
    rw [add_mulVec, dotProduct_add, dot_frozen]
    exact add_pos (h.2 v hv) (h.2 v hv)
  · intro h
    refine ⟨hm, fun v hv => ?_⟩
    have hh := h v hv
    rw [add_mulVec, dotProduct_add, dot_frozen] at hh
    linarith only [hh]

def certificate (c : Code) (m : ℕ) (U : SQMat m) : SQMat m :=
  cert (B 11 m) (Yc c m) (Zc c m) U (gain m)

def witness (c : Code) (m : ℕ) : SQMat m :=
  optimal (B 11 m) (Yc c m) (Zc c m) (gain m)

theorem pass_iff_certificate (c : Code) (m : ℕ) (hm : 0 < m) :
    Pass c m ↔ ∃ U : SQMat m, Strict (certificate c m U) :=
  (pass_iff_twice c m hm).trans
    (strict_iff_cert (B 11 m) (K 11 m) (Yc c m) (Zc c m) (gain m)
      (B_symm 11 m) (K_symm 11 m) (Yc_symm c m) (Zc_symm c m)
      (B_mul_K 11 m (by decide)) (K_mul_B 11 m (by decide)) (gain_pos hm)
      (B_pos 11 m (by decide)))

theorem pass_iff_witness (c : Code) (m : ℕ) (hm : 0 < m) :
    Pass c m ↔ Strict (certificate c m (witness c m)) :=
  (pass_iff_twice c m hm).trans
    (strict_iff_optimal (B 11 m) (K 11 m) (Yc c m) (Zc c m) (gain m)
      (B_symm 11 m) (K_symm 11 m) (Yc_symm c m) (Zc_symm c m)
      (B_mul_K 11 m (by decide)) (K_mul_B 11 m (by decide)) (gain_pos hm)
      (B_pos 11 m (by decide)))

end URHFive
end
