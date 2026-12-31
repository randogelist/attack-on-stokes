import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedBatch250

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def adaptiveBlock (K step count : ℕ) : ℕ :=
  ((List.range count).foldl
    (fun (a : (ℕ × ℕ × ℕ × ℕ) × ℕ) j =>
      let next := fixedPoint (K+step*(j+1))
      (next,a.2+fixedContribution a.1 next))
    (fixedPoint K,0)).2

def adaptiveRegions : List (ℕ × ℕ × ℕ) :=
  [(675000,5,1000),(680000,10,1500),(695000,20,500),
   (705000,50,300),(720000,100,1050)]

def adaptiveTotal : ℕ :=
  (adaptiveRegions.map (fun r => adaptiveBlock r.1 r.2.1 r.2.2)).sum

theorem adaptiveCount :
    (adaptiveRegions.map (fun r => r.2.2)).sum = 4350 := by decide

theorem adaptiveGeometry :
    675000+5*1000 = (680000 : ℕ) ∧
    680000+10*1500 = (695000 : ℕ) ∧
    695000+20*500 = (705000 : ℕ) ∧
    705000+50*300 = (720000 : ℕ) ∧
    720000+100*1050 = (825000 : ℕ) := by decide

theorem adaptiveStepFive (K n : ℕ) :
    adaptiveBlock K 5 n = fixedBlock K n := rfl

end CollatzDeltaOne.PotentialImprovement.Evaluator
