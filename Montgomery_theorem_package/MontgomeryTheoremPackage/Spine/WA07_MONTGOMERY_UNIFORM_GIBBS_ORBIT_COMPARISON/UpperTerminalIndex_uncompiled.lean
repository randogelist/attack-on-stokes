import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthDini_uncompiled
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- The dyadic fourth-wavelet grid has a first inactive shell. -/
theorem upperFourthTerminalIndexExists :
    UpperFourthTerminalIndexExists := by
  intro Y
  classical
  have hB : 1 < upperBlockY Y := by
    unfold upperBlockY
    have hY : (0 : ℝ) ≤ Y := by positivity
    linarith
  have hlog : 0 < Real.log (upperBlockY Y) :=
    Real.log_pos hB
  have hexists : ∃ J : ℕ, ¬ upperFourthActive Y J := by
    obtain ⟨J, hJ⟩ :=
      pow_unbounded_of_one_lt
        (upperFourthTerminalHeight Y /
          Real.log (upperBlockY Y))
        (by norm_num : (1 : ℝ) < 2)
    refine ⟨J, ?_⟩
    unfold upperFourthActive upperShellHeight
    have hmul :
        upperFourthTerminalHeight Y <
          (2 : ℝ) ^ J * Real.log (upperBlockY Y) := by
      exact (div_lt_iff₀ hlog).mp hJ
    exact not_lt_of_ge hmul.le
  let J := Nat.find hexists
  refine ⟨J, ?_, Nat.find_spec hexists⟩
  intro shell hs
  by_contra hbad
  have hle : J ≤ shell :=
    Nat.find_min' hexists hbad
  omega

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
