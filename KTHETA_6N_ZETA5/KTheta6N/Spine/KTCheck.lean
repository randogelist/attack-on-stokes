import KTheta6N.Spine.KTMiddle
import KTheta6N.Spine.KTHigh
import KTheta6N.Spine.KThetaAnalyticJoin

namespace KTheta

structure Witness where
  family : String
  shift : Nat
  mass : List Int
  tangent : List Int
deriving DecidableEq, Repr

def familyTag : String := "KTHETA_8_1_5_6_V1"
def frozen : Witness := ⟨familyTag,1, Analytic.weights, Analytic.points⟩
def bandRate (shift : Nat) : ℚ := (middleTotalAt shift : ℚ) / 1000000
def margin (w : Witness) : ℚ := 976/25 + High.rate - 1/3 + bandRate w.shift

def check (w : Witness) : Bool :=
  decide (w.family = familyTag ∧ w.shift ≤ 15) &&
  High.check && Analytic.checkAt w.mass w.tangent && decide (0 < margin w)

theorem margin_frozen : margin frozen = 109237/150000 := by
  change (976/25 : ℚ) + High.rate - 1/3 + (middleTotalAt 1 : ℚ)/1000000 = _
  rw [High.rate_exact, middleTotalAt_frozen]
  norm_num

theorem check_frozen : check frozen = true := by
  have htag : decide (frozen.family = familyTag ∧ frozen.shift ≤ 15) = true := by decide
  have ha : Analytic.checkAt frozen.mass frozen.tangent = true := Analytic.checkAt_frozen
  simp only [check, htag, High.check_pass, ha, Bool.true_and, margin_frozen] <;> decide +kernel

theorem admitted_margin {w : Witness} (hw : check w = true) : 0 < margin w := by
  by_contra hn
  simp [check, hn] at hw

end KTheta
