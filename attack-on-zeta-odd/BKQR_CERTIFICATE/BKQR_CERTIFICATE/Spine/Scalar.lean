import BKQR_CERTIFICATE.Spine.Compact

/-! A finite-integer form of the level 16 scalar obligation. -/
namespace BKQ.Certificate
noncomputable section

def replayDepth : Order → ℕ
  | .five => 474
  | .seven => 663

theorem depth16 (s : Order) : depth s 16 = replayDepth s := by
  have hstart : startDepth s 16 = replayDepth s := by cases s <;> decide
  apply le_antisymm
  · unfold depth
    apply Nat.find_min' (depth_exists s 16)
    exact ⟨le_of_eq hstart, by cases s <;> decide⟩
  · exact hstart.ge.trans (depth_spec s 16).1

def sumReplay (s : Order) : Prop :=
  (etaScale s : ℤ) * (signedSum s (replayDepth s) - ((replayDepth s : ℤ) + 1)) =
    (numerator16 s : ℤ)

theorem scalar_of_sumReplay (s : Order) (hSum : sumReplay s) : ScalarReplay s := by
  have hDen : (etaScale s - 1) * 2 ^ replayDepth s = denominator16 s := by
    cases s <;> decide
  have top : (etaScale s : ℝ) *
      ((signedSum s (replayDepth s) : ℝ) - ((replayDepth s : ℝ) + 1)) =
      (numerator16 s : ℝ) := by
    unfold sumReplay at hSum
    exact_mod_cast hSum
  have bot : ((etaScale s - 1 : ℕ) : ℝ) * (2 : ℝ) ^ replayDepth s =
      (denominator16 s : ℝ) := by
    exact_mod_cast hDen
  unfold ScalarReplay lower
  rw [depth16, top, bot]

end
end BKQ.Certificate
