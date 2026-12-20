import QQRH_PartB.Spine.Assembly
import QQRH_PartB.Spine.Threshold

namespace QQRHPrimeRootArithmetic.PartB
open PrimeSeedAdmissibility

theorem chain_lower (n : ℕ) : n ≤ primeChain 5 n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (primeChain_step_gt (p := 5) (by decide)
      (by decide) n))

theorem factor16_of_eventual (R : TermRounding) (G : EventualRaw) :
    PrimeRootFactor16 score := by
  obtain ⟨N,hs⟩ := score_eventually_zero R G
  intro L
  let n := max L (max N 1024)
  have hn : max N 1024 ≤ n := le_max_right _ _
  have hp := hn.trans (chain_lower n)
  have hq := (hn.trans (Nat.le_succ n)).trans (chain_lower (n + 1))
  refine ⟨n, le_max_left _ _, (le_max_right _ _).trans hp, ?_⟩
  rw [hs _ ((le_max_left _ _).trans hq)]
  exact Nat.zero_le _

theorem partB_of_eventual (R : TermRounding) (G : EventualRaw) : CX_this score := by
  have hf := factor16_of_eventual R G
  exact ⟨⟨jump14, jump14Infinite, ⟨fun _ => reflectCap, fun _ => hf⟩⟩, hf⟩

end QQRHPrimeRootArithmetic.PartB
