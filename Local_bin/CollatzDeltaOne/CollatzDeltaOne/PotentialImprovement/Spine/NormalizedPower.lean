import CollatzDeltaOne.PotentialImprovement.Spine.FixedProduct

namespace CollatzDeltaOne.PotentialImprovement

def bitExponent (bits : List Bool) : ℕ :=
  bits.foldl (fun n b => 2*n + if b then 1 else 0) 0

def bitPower (P a : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (fun v b =>
    let q := mulDown P v v
    if b then mulDown P q a else q) P

def bits583 : List Bool :=
  [true,false,false,true,false,false,false,true,true,true]

theorem bits583_value : bitExponent bits583 = 583 := by decide

def normalizedBase : ℕ := ratioDown (10^24) (5^28) (2^65)

theorem normalizedBase_value :
    normalizedBase = 1009741958682895110927012 := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem normalizedPower_value :
    bitPower (10^24) normalizedBase bits583 =
      284882055746363700261459820 := by decide

theorem bitStepSound (P a v n : ℕ) (x : ℝ)
    (hp : 0 < P) (ha : (a : ℝ)/P ≤ x)
    (hv : (v : ℝ)/P ≤ x^n) (b : Bool) :
    ((if b then mulDown P (mulDown P v v) a
       else mulDown P v v : ℕ) : ℝ)/P ≤
      x^(2*n + if b then 1 else 0) := by
  have hs := mulDown_bound P v v _ _ hp hv hv
  cases b
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    rw [two_mul, pow_add]
    exact hs
  · simp only [if_true]
    rw [pow_add, pow_one, two_mul, pow_add]
    exact mulDown_bound P _ a _ x hp hs ha

end CollatzDeltaOne.PotentialImprovement
