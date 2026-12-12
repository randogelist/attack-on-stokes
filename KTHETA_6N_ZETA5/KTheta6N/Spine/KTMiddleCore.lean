import Mathlib

/-! ## Finite middle-prime integral -/

namespace KTheta

/- Exact midpoint certificate for v(x)=floor(18/x)-shift. The frozen shift is 1.
  The reciprocal coordinate is y=1/x.  We scale y by 1008, the lcm of
  2,7,9,12,16,18. Each unit interval for y has the same break residues.
  Every cell value is the floor of one million times its integrated
  midpoint profile; signed division uses Euclidean integer division. -/

def middleGridDen : Nat := 1008

def middleGridResidues : List Nat := [0, 56, 63, 84, 112, 126, 144, 168, 189, 224, 252, 280, 288, 315, 336, 378, 392, 420, 432, 441, 448, 504, 560, 567, 576, 588, 616, 630, 672, 693, 720, 728, 756, 784, 819, 840, 864, 882, 896, 924, 945, 952, 1008]

def middleBreakResidue (r : Nat) : Bool :=
  r % 504 == 0 || r % 144 == 0 || r % 112 == 0 ||
  r % 84 == 0 || r % 63 == 0 || r % 56 == 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem middleGridResidues_exact :
    (List.range 1009).filter middleBreakResidue = middleGridResidues := by decide +kernel

/-- End of the reflected class interval, in units of 1/(2b), at x=a/b. -/
def middleClassCut (a b A : Nat) : Nat :=
  let r := (A*b) % a
  2 * min r (a-r)

/-- Class count in the interior of the interval (lo,hi) in 2b coordinates. -/
def middleNodes (a b lo hi A : Nat) : Nat :=
  let q := (A*b) / a
  let r := (A*b) % a
  2*q + (if lo+hi < 4*r then 1 else 0) +
    (if 4*(a-r) < lo+hi then 1 else 0)

def middleDeficit (a b lo hi : Nat) (v : Int) : Int :=
  let alpha : Int :=
    5 * (middleNodes a b lo hi 1 : Int) - (middleNodes a b lo hi 8 : Int)
  let excess : Nat := (v-alpha+1).toNat
  ((hi-lo : Nat) : Int) * (((excess*excess)/4 : Nat) : Int)

/-- Signed numerator of the profile at x=a/b, with denominator 2b. -/
def middleNumeratorAt (shift a b : Nat) : Int :=
  let v : Int := (((18*b)/a : Nat) : Int) - (shift : Int)
  let m := (12*b)/a
  let k1 := middleClassCut a b 1
  let k8 := middleClassCut a b 8
  let l := min k1 k8
  let r := max k1 k8
  let base : Int :=
    12 * (((8*b)/a : Nat) : Int) - 60 * ((b/a : Nat) : Int) -
      12 * (m : Int) - 24 + 6*v
  (2 * (b : Int)) * base + ((a*m*(m+1) : Nat) : Int) -
    middleDeficit a b 0 l v - middleDeficit a b l r v -
    middleDeficit a b r a v

/-- A and B are consecutive scaled reciprocal endpoints, with 0<A<B.
  The endpoints in x are 1008/B and 1008/A, their midpoint has positive
  numerator 1008(A+B) and denominator 2AB, and their width is
  1008(B-A)/(AB). These expressions may be used without reducing x. -/
def middleCellAt (shift A B : Nat) : Int :=
  let a := middleGridDen * (A+B)
  let b := 2*A*B
  ((1000000 * middleGridDen * (B-A) : Nat) : Int) * middleNumeratorAt shift a b /
    ((2*b*A*B : Nat) : Int)

def middleFromAt (shift block previous : Nat) : List Nat → Int
  | [] => 0
  | r :: rest =>
    middleCellAt shift (middleGridDen*block+previous) (middleGridDen*block+r) +
      middleFromAt shift block r rest

def middleGridSumAt (shift block : Nat) : List Nat → Int
  | [] => 0
  | r :: rest => middleFromAt shift block r rest

def middleFullBlockAt (shift block : Nat) : Int :=
  middleGridSumAt shift block middleGridResidues

def middleBandLowAt (shift : Nat) : Nat → Int
  | 0 => 0
  | n+1 => middleBandLowAt shift n + middleFullBlockAt shift (n+1)

def middleGridOneTwo : List Nat :=
  middleGridResidues.filter (fun r => decide (504 ≤ r))

def middleGridTwoThree : List Nat :=
  middleGridResidues.filter (fun r => decide (336 ≤ r ∧ r ≤ 504))

def middleBandOneTwoAt (shift : Nat) : Int :=
  middleGridSumAt shift 0 middleGridOneTwo

def middleBandTwoThreeAt (shift : Nat) : Int :=
  middleGridSumAt shift 0 middleGridTwoThree

def middleTotalAt (shift : Nat) : Int :=
  middleBandLowAt shift 107 + middleBandOneTwoAt shift + middleBandTwoThreeAt shift

/- Frozen names are specializations of the parameterized computation. -/
abbrev middleNumerator := middleNumeratorAt 1
abbrev middleCell := middleCellAt 1
abbrev middleFrom := middleFromAt 1
abbrev middleGridSum := middleGridSumAt 1
abbrev middleFullBlock := middleFullBlockAt 1
abbrev middleBandLow := middleBandLowAt 1
abbrev middleBandOneTwo := middleBandOneTwoAt 1
abbrev middleBandTwoThree := middleBandTwoThreeAt 1

def middleCounts : Nat × Nat × Nat :=
  (107*(middleGridResidues.length-1), middleGridOneTwo.length-1,
    middleGridTwoThree.length-1)

theorem middleCounts_exact : middleCounts = (4494,21,7) := by decide


/-- Sum of the next count full reciprocal-unit blocks after start. -/
def middleSlice (start : Nat) : Nat → Int
  | 0 => 0
  | count+1 => middleSlice start count + middleFullBlock (start + count + 1)

theorem middleBandLow_split (start count : Nat) :
    middleBandLow (start + count) = middleBandLow start + middleSlice start count := by
  induction count with
  | zero => simp [middleSlice]
  | succ count ih =>
    change middleBandLow (start + count) + middleFullBlock (start + count + 1) =
      middleBandLow start + (middleSlice start count + middleFullBlock (start + count + 1))
    rw [ih, add_assoc]

end KTheta
