import CollatzDeltaOne.PotentialImprovement.Evaluator.main

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def heights : List ℕ := List.range 21
def levels : List ℕ := (List.range 21).map (· + 1)

def heightWeight (j : ℕ) : ℕ :=
  267943365635^j * (10^12)^(20-j)

def heightMass (m d : ℕ) : ℕ :=
  heights.foldl (fun a j =>
    if d ≤ j ∧ j % 3 ≠ m then a + heightWeight j else a) 0

def betaClass (m d : ℕ) : ℕ :=
  (P * heightMass m d + heightMass m 0 - 1) / heightMass m 0

def betaUpper (d : ℕ) : ℕ :=
  max (betaClass 0 d) (max (betaClass 1 d) (betaClass 2 d))

def bracket (K d : ℕ) : ℕ :=
  342 * 512 * 10000 * (P-betaUpper d) * fDen K -
    1087417292 * fNum K * P

def retainedFloor (K : ℕ) : ℕ :=
  2^18 * (levels.foldl (fun a d =>
    a + priceDifference d * bracket K d) 0) /
    (10^10 * 512 * P * fDen K)

def activePrice (K : ℕ) : ℕ :=
  levels.foldl (fun a d =>
    if 0 < bracket K d then a + priceDifference d else a) 0

def slopeFloor (K : ℕ) : ℕ :=
  512 * 1087417292 * fNum K * activePrice K * 1000000 * uDen K /
    (10^10 * fDen K * 33 * K * uNum)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem heightRegression :
    betaUpper 2 = 226492763696062234209709 ∧
    betaUpper 5 = 4356957822330706165224 ∧
    betaUpper 20 = 10502230299047 ∧
    betaUpper 21 = 0 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
