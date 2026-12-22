import URHFive.Spine.Remainder
import URHFive.Spine.Check

/-! The constructive endpoints E01–E05 for the unchanged arithmetic predicate.
There is no assertion that the required positive witnesses occur cofinally. -/
set_option autoImplicit false
namespace URHFive
open URHConditional

theorem partA_iff_witness (C : ℕ → Code) :
    PartA C ↔ ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ 0 < m ∧
      Strict (certificate (C r) m (witness (C r) m)) := by
  constructor
  · intro h r M
    obtain ⟨m, hm, hp⟩ := h r M
    exact ⟨m, hm, hp.1, (pass_iff_witness (C r) m hp.1).mp hp⟩
  · intro h r M
    obtain ⟨m, hm, pos, hw⟩ := h r M
    exact ⟨m, hm, (pass_iff_witness (C r) m pos).mpr hw⟩

theorem partA_iff_checked (C : ℕ → Code) :
    PartA C ↔ ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧
      ∃ U : SQMat m, checkCertificate (C r) m U = true := by
  unfold PartA CX_PICK
  simp only [pass_iff_checkCertificate]

end URHFive

#print axioms URHFive.sample_remainder
#print axioms URHFive.jacobi_fraction
#print axioms URHFive.jacobi_energy
#print axioms URHFive.gp_jacobi_diag
#print axioms URHFive.gp_jacobi_entry
#print axioms URHFive.frozen_signed_differences
#print axioms URHFive.grid_square_completion
#print axioms URHFive.optimal_normal
#print axioms URHFive.pass_iff_certificate
#print axioms URHFive.pass_iff_witness
#print axioms URHFive.pass_iff_checkCertificate
#print axioms URHFive.partA_iff_witness
#print axioms URHFive.partA_iff_checked
