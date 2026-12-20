import QQRH_PartB.Spine.Gaussian
import QQRH_PartB.Spine.Jump
import QQRH_PartB.Spine.Cap

namespace QQRHPrimeRootArithmetic.PartB
open PrimeSeedAdmissibility RHRed.Box

/-- Only the factor branch needs the score estimates. -/
theorem everyEdge (R : TermRounding) (M : XiMass) (G : PrimeGaussian) (n : ℕ) :
    score (primeChain 5 (n + 1)) ≤ 16 * score (primeChain 5 n) := by
  simp only [score_zero R M G, mul_zero, le_refl]

private theorem index_le_chain (n : ℕ) : n ≤ primeChain 5 n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := primeChain_step_gt (p := 5) (by decide) (by decide) n
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem factor16 (R : TermRounding) (M : XiMass) (G : PrimeGaussian) :
    PrimeRootFactor16 score := by
  intro L
  let n := max L 1024
  exact ⟨n, le_max_left _ _, le_trans (le_max_right _ _) (index_le_chain n),
    everyEdge R M G n⟩

/-- Both sides are separately obtained from the declared basis here.
    The independent score-detection argument is in §09 of the paper. -/
theorem frozenBX (R : TermRounding) (M : XiMass) (G : PrimeGaussian) :
    PrimeRootArithmeticBX score :=
  ⟨jump14, jump14Infinite, ⟨fun _ => reflectCap, fun _ => factor16 R M G⟩⟩

end QQRHPrimeRootArithmetic.PartB
