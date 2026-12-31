import CollatzDeltaOne.PotentialImprovement.Evaluator.Sum

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def blockSum (start count : ℕ) : ℕ :=
  let r := (List.range count).foldl
    (fun (a : (ℕ × ℕ × ℕ) × ℕ) j =>
      let next := point (570005 + 5*(start+j))
      (next, a.2 + contribution a.1 next))
    (point (570000+5*start), 0)
  r.2

def terminalSum : ℕ :=
  let p := point 900000
  integerLower P p.1 p.2.1 p.2.2

def blockedCertificate : ℕ :=
  (List.range 66).foldl (fun a j => a + blockSum (1000*j) 1000) 0 +
    terminalSum

end CollatzDeltaOne.PotentialImprovement.Evaluator
