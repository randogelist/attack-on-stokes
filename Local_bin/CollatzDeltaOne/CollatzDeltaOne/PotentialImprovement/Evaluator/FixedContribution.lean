import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedRows
import CollatzDeltaOne.PotentialImprovement.Evaluator.FastPilot

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def fixedPoint (K : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let ul := uDown K
  let uh := uUp K
  let fl := fDown K
  let fh := fUp K
  let loss := 1087417292 * fh
  let sums := fastTable.foldl (fun (a : ℕ × ℕ) r =>
    let x := 342*512*10000*r.1-loss
    if 0 < x then (a.1+r.2*x,a.2+r.2) else a) (0,0)
  (ul, uh,
    2^18*sums.1/(10^10*512*P),
    512*1087417292*fl*sums.2*1000000/(10^10*33*K*uh))

def fixedContribution (a b : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  integerLower P (a.1-b.2.1) a.2.2.1 a.2.2.2

def fixedPilot : ℕ :=
  ((List.range 25).foldl
    (fun (a : (ℕ × ℕ × ℕ × ℕ) × ℕ) j =>
      let next := fixedPoint (680005+5*j)
      (next,a.2+fixedContribution a.1 next))
    (fixedPoint 680000,0)).2

theorem fixedWidth_sound (ul uh : ℕ) (u v : ℝ)
    (hp : 0 < P) (hu : (ul : ℝ)/P ≤ u)
    (hv : v ≤ (uh : ℝ)/P) (hvu : v ≤ u) :
    ((ul-uh : ℕ) : ℝ)/P ≤ u-v := by
  by_cases h : uh ≤ ul
  · rw [Nat.cast_sub h]
    rw [sub_div]
    linarith
  · have hz : ul-uh = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hz]
    simp
    linarith

end CollatzDeltaOne.PotentialImprovement.Evaluator
