import CanonicalURH.M149Transfer.Spine.Threshold176

/-! Homogeneous pointwise certificates for (176). The inverse column
attains equality in the evaluation estimate without any rescaling. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer

abbrev Gaussian176 (L : ℕ) := Fin (L + 1) → ℚ × ℚ

variable {L : ℕ}

/-- The coordinate convention is the same as for the rounded Taylor data. -/
def gaussian176 (a : Gaussian176 L) : Coeff L :=
  fun i => ((a i).1 : ℂ) + ((a i).2 : ℂ) * Complex.I

namespace Blocks
variable (B : Blocks L)

theorem solve176_eval_ne (k : ℕ) (z : ℂ) :
    peval (B.solve176 k z) z ≠ 0 := by
  rw [B.peval_solve176, ← B.kernel176_eq]
  exact Complex.ofReal_ne_zero.mpr (B.kernel176_pos k z).ne'

theorem solve176_norm_sq (k : ℕ) (z : ℂ) :
    ‖peval (B.solve176 k z) z‖ ^ 2 =
      B.kernel176 k z * B.cost176 k (B.solve176 k z) := by
  rw [B.peval_solve176, ← B.kernel176_eq, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (B.kernel176_pos k z), sq]

/-- At the closed threshold the unnormalized solution itself is a witness. -/
theorem solve176_homogeneous (k : ℕ) (z : ℂ) (h : B.value176 k z ≤ 1) :
    peval (B.solve176 k z) z ≠ 0 ∧
    margin z ^ (2*L) * B.cost176 k (B.solve176 k z) ≤ ‖peval (B.solve176 k z) z‖ ^ 2 := by
  refine ⟨B.solve176_eval_ne k z, ?_⟩
  unfold value176 at h
  rw [div_le_iff₀ (B.kernel176_pos k z), one_mul] at h
  rw [B.solve176_norm_sq]
  exact mul_le_mul_of_nonneg_right h (B.cost176_nonneg k _)

theorem cost176_pos_of_eval_ne (k : ℕ) (z : ℂ) {q : Coeff L} (hq : peval q z ≠ 0) :
    0 < B.cost176 k q := by
  have hp : 0 < ‖peval q z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hq) 2
  by_contra! h
  exact (not_le_of_gt hp) ((B.eval_kernel176 k q z).trans
    (mul_nonpos_of_nonneg_of_nonpos (B.kernel176_pos k z).le h))

/-- The nonzero evaluation prevents the zero vector from passing a weak test. -/
theorem value176_le_iff_vector (k : ℕ) (z : ℂ) :
    B.value176 k z ≤ 1 ↔ ∃ q : Coeff L, peval q z ≠ 0 ∧
      margin z ^ (2*L) * B.cost176 k q ≤ ‖peval q z‖ ^ 2 := by
  constructor
  · intro h
    exact ⟨B.solve176 k z, B.solve176_homogeneous k z h⟩
  · rintro ⟨q,hq,hc⟩
    unfold value176
    rw [div_le_iff₀ (B.kernel176_pos k z), one_mul]
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h (B.cost176_pos_of_eval_ne k z hq)
    exact (not_le_of_gt hlt) (hc.trans (B.eval_kernel176 k q z))

theorem value176_lt_iff_vector (k : ℕ) (z : ℂ) :
    B.value176 k z < 1 ↔ ∃ q : Coeff L, peval q z ≠ 0 ∧
      margin z ^ (2*L) * B.cost176 k q < ‖peval q z‖ ^ 2 := by
  unfold value176
  rw [div_lt_iff₀ (B.kernel176_pos k z), one_mul]
  constructor
  · intro h
    have hn := B.solve176_eval_ne k z
    refine ⟨B.solve176 k z, hn, ?_⟩
    rw [B.solve176_norm_sq]
    exact mul_lt_mul_of_pos_right h (B.cost176_pos_of_eval_ne k z hn)
  · rintro ⟨q,_,hc⟩
    by_contra! h
    exact (not_le_of_gt hc) ((B.eval_kernel176 k q z).trans
      (mul_le_mul_of_nonneg_right h (B.cost176_nonneg k q)))

end Blocks
end UniversalRHTransfer
end
