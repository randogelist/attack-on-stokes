import CollatzDeltaOne.PotentialImprovement.Evaluator.TableMassBound
import CollatzDeltaOne.PotentialImprovement.Evaluator.TableSlopeBound
import CollatzDeltaOne.PotentialImprovement.Spine.ConcreteRetainedIntegral

open MeasureTheory intervalIntegral

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem localContributionSound (K L : ℕ) (hK : 570000 ≤ K) (hKL : K ≤ L) :
    (fixedContribution (fixedPoint K) (fixedPoint L) : ℝ)/P ≤
      ∫ x in ((K:ℝ)/1000000)..((L:ℝ)/1000000),
        tableMass x*(33*analyticA x*analyticU normC x) := by
  have hk : 0 < K := by omega
  have hl : 0 < L := by omega
  let a : ℝ := (K:ℝ)/1000000
  let b : ℝ := (L:ℝ)/1000000
  have ha : (57:ℝ)/100 ≤ a := by
    dsimp [a]
    have h : (570000:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hab : a ≤ b := by
    dsimp [a,b]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hKL) (by norm_num)
  have hU := analyticU_antitone normC a b normC_pos (by linarith) hab
  have hwidth := fixedWidth_sound (uDown K) (uUp L)
    (analyticU normC a) (analyticU normC b) (by decide)
    (analyticEnclosure K hk).1.1 (analyticEnclosure L hl).1.2 hU
  have hm := tableMassBound K hk
  have hg := tableSlopeBound K hk
  have hd : (((fixedPoint K).1-(fixedPoint L).2.1 : ℕ):ℝ)/P ≤
      analyticU normC a-analyticU normC b := by
    rw [fixedPointDecompose K, fixedPointDecompose L]
    exact hwidth
  unfold fixedContribution
  apply (localCertificate P _ _ _ _ _ _ (by decide) hd hm hg).trans
  have hi := concreteRetainedIntegral tableIndices tableWeight tableBracket tableLoss
    normC normD a b tableLoss_nonneg normC_pos normD_pos ha hab
    (fun i _ => tableWeight_nonneg i)
  change tableMass a*(analyticU normC a-analyticU normC b) +
    tableSlope a/2*(analyticU normC a-analyticU normC b)^2 ≤ _ at hi
  convert hi using 1 <;> ring

end CollatzDeltaOne.PotentialImprovement.Evaluator
