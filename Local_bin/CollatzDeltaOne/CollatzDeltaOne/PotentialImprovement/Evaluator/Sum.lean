import CollatzDeltaOne.PotentialImprovement.Evaluator.Retained

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def heightTable : List (ℕ × ℕ) :=
  levels.map (fun d => (P-betaUpper d, priceDifference d))

def point (K : ℕ) : ℕ × ℕ × ℕ :=
  let un := uNum
  let ud := uDen K
  let fn := fNum K
  let fd := fDen K
  let loss := 1087417292 * fn * P
  let sums := heightTable.foldl (fun (a : ℕ × ℕ) r =>
    let x := 342 * 512 * 10000 * r.1 * fd - loss
    if 0 < x then (a.1 + r.2*x, a.2+r.2) else a) (0,0)
  (P*un/ud,
   2^18*sums.1/(10^10*512*P*fd),
   512*1087417292*fn*sums.2*1000000*ud/(10^10*fd*33*K*un))

def contribution (a b : ℕ × ℕ × ℕ) : ℕ :=
  integerLower P (a.1-b.1-1) a.2.1 a.2.2

def certificateSum : ℕ :=
  let result := (List.range 66000).foldl
    (fun (a : (ℕ × ℕ × ℕ) × ℕ) j =>
      let next := point (570005 + 5*j)
      (next, a.2 + contribution a.1 next))
    (point 570000, 0)
  result.2 + integerLower P result.1.1 result.1.2.1 result.1.2.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pointRegression :
    (point 570000).1 = 25041210765187347233214490371373949 ∧
    (point 900000).1 = 239401586116 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
