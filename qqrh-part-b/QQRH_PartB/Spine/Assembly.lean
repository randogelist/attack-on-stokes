import QQRH_PartB.Spine.Gaussian
import QQRH_PartB.Spine.Jump
import RHNative.ZeroExclusion

namespace QQRHPrimeRootArithmetic.PartB
open PrimeSeedAdmissibility RHRed.Box

/-- Only the factor branch needs the score estimates. -/
theorem everyEdge (R : TermRounding) (M : XiMass) (G : PrimeGaussian) (n : ℕ) :
    score (primeChain 5 (n + 1)) ≤ 16 * score (primeChain 5 n) := by
  rw [score_zero R M G, score_zero R M G]
  simp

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

/-- An independent route to the RH side of the frozen equivalence.
    The same project estimate bounds every finite scale. For a fixed
    right-hand zero choose a single scale exceeding its permitted cap. -/
theorem reflectCap : _root_.RiemannHypothesis := by
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro z hhalf hone hzeta
  have hz : z ∈ zeros (|z.im| + 1) := by
    refine ⟨by linarith, hone, by linarith, ?_⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzeta
  let δ : ℝ := z.re - 1 / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  let y : ℝ := 4 + 2 / δ
  have hy : 4 ≤ y := le_add_of_nonneg_right (by positivity)
  have he : 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hc := cap he hz
  rw [Real.sqrt_eq_rpow] at hc
  have hp := Real.exp_pos y
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hp _) hc
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow hp, Real.log_rpow hp, Real.log_exp] at hl
  have hprod : δ * y = 4 * δ + 2 := by
    dsimp [y]
    field_simp
    <;> ring
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  dsimp only [δ] at hprod hd
  linarith only [hprod, hd, hl, hlog]

/-- Both sides are separately obtained from the declared basis here.
    The independent score-detection argument is in §09 of the paper. -/
theorem frozenBX (R : TermRounding) (M : XiMass) (G : PrimeGaussian) :
    PrimeRootArithmeticBX score :=
  ⟨jump14, jump14Infinite, ⟨fun _ => reflectCap, fun _ => factor16 R M G⟩⟩

end QQRHPrimeRootArithmetic.PartB
