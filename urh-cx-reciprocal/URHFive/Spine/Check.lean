import URHFive.Spine.Attach
import URHPivot.Spine.Schur

/-! E05. The checker receives a rational witness and does not compute an inverse. -/
set_option autoImplicit false
namespace URHFive
open URHConditional Matrix

def positiveQ : (m : ℕ) → Pivot.MatQ m → Bool
  | 0, _ => true
  | m+1, A => decide (0 < A 0 0) && positiveQ m (Pivot.stepQ A)

theorem positiveQ_iff (m : ℕ) (A : Pivot.MatQ m) (hs : Pivot.SymmQ A) :
    positiveQ m A = true ↔ Pivot.Positive A := by
  induction m with
  | zero =>
    constructor
    · intro _ v hv
      exact False.elim (hv (funext fun i => Fin.elim0 i))
    · intro _
      rfl
  | succ m ih =>
    rw [positiveQ, Bool.and_eq_true, decide_eq_true_eq, Pivot.positive_iff_step hs,
      ih _ (Pivot.step_symm hs)]

theorem positive_iff_strict {m : ℕ} (A : SQMat m) :
    Pivot.Positive A ↔ Strict A := by
  have he (v : Fin m → ℚ) : dotProduct v (A *ᵥ v) = Pivot.form A v := by
    change (∑ i : Fin m, v i * ∑ j : Fin m, A i j * v j) = _
    simp only [Pivot.form, Finset.mul_sum, mul_assoc]
  simp only [Strict, Pivot.Positive, he]

theorem certificate_symm (c : Code) (m : ℕ) (U : SQMat m) :
    Pivot.SymmQ (certificate c m U) := by
  have ht : (certificate c m U)ᵀ = certificate c m U := by
    simp only [certificate, cert, transpose_sub, transpose_smul, transpose_mul,
      transpose_transpose, B_symm, Matrix.mul_assoc]
  intro i j
  exact congrArg (fun A : SQMat m => A j i) ht

def checkCertificate (c : Code) (m : ℕ) (U : SQMat m) : Bool :=
  decide (0 < m) && positiveQ m (certificate c m U)

theorem pass_iff_checkCertificate (c : Code) (m : ℕ) :
    Pass c m ↔ ∃ U : SQMat m, checkCertificate c m U = true := by
  have he (U : SQMat m) : checkCertificate c m U = true ↔
      0 < m ∧ Strict (certificate c m U) := by
    rw [checkCertificate, Bool.and_eq_true, decide_eq_true_eq,
      positiveQ_iff m _ (certificate_symm c m U), positive_iff_strict (certificate c m U)]
  constructor
  · intro h
    obtain ⟨U,hu⟩ := (pass_iff_certificate c m h.1).mp h
    exact ⟨U,(he U).mpr ⟨h.1,hu⟩⟩
  · rintro ⟨U,hu⟩
    obtain ⟨hm,hc⟩ := (he U).mp hu
    exact (pass_iff_certificate c m hm).mpr ⟨U,hc⟩

end URHFive
