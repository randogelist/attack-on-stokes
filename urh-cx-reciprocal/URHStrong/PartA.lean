import URHStrong.Spine.FullEstimate
import URHStrong.Spine.BlockEstimate
import URHStrong.Spine.GridMargin
import URHStrong.Spine.Elimination

/-! Stage 01 of URHStrong. The conclusion quantifies over all arithmetic
codes. It does not choose rows, change the bias of an analytical family,
or assume that a residual subspace is positive. -/
set_option autoImplicit false
noncomputable section

namespace URHStrong
open Moments
open URHConditional (Code Pass)

theorem fullGrid_unconditional : FullGrid := by
  intro c m d b hm hd hc
  have H : ∀ v : Fin m → ℚ, Margin (atBias c b) m v := by
    intro v
    by_cases h : m = 1
    · subst m
      exact margin_one _ v
    · exact margin_of_raw _ v (by omega) (full_raw c v d b hm hd hc)
  exact ⟨pass_of_margin _ m hm H, H⟩

theorem blockReduction_unconditional : BlockReduction := by
  intro c m h mode hm ok
  have H : ∀ v : Fin m → ℚ, Block mode h v → Margin c m v := by
    intro v hv
    by_cases he : m = 1
    · subst m
      exact margin_one _ v
    · exact margin_of_raw _ v (by omega) (block_raw c v h mode hm ok hv)
  exact ⟨H, pass_iff_residual c m h mode hm H⟩

theorem partA_unconditional : PartA :=
  ⟨fullGrid_unconditional, blockReduction_unconditional⟩

theorem pass_of_certificate_unconditional {c : Code} {m b : ℕ} (hm : 1 ≤ m)
    (cert : Certificate c m b) : Pass (atBias c b) m :=
  pass_of_certificate partA_unconditional hm cert

theorem least_passing_bias_unconditional (c : Code) (m : ℕ) (hm : 1 ≤ m) :
    ∃ b : ℕ, Pass (atBias c b) m ∧
      (∀ a : ℕ, Pass (atBias c a) m → b ≤ a) ∧
      ∀ d : ℕ, 1 ≤ d → b ≤ cap c m d :=
  least_passing_bias partA_unconditional c m hm

end URHStrong
end

#print axioms URHStrong.fullGrid_unconditional
#print axioms URHStrong.blockReduction_unconditional
#print axioms URHStrong.partA_unconditional
#print axioms URHStrong.pass_of_certificate_unconditional
#print axioms URHStrong.least_passing_bias_unconditional
