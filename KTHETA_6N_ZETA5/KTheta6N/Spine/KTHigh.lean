import Mathlib

/-! ## High-prime calculation, witness and net margin -/

namespace KTheta.High

/-- Each tuple holds the endpoints, slope and intercept on one open strip. -/
structure Strip where
  left : ℚ
  right : ℚ
  slope : ℚ
  intercept : ℚ
deriving DecidableEq

def pieces : List Strip :=
  [⟨3,7/2,15,-62⟩, ⟨7/2,4,5,-27⟩, ⟨4,9/2,2,-27⟩,
   ⟨9/2,6,10,-63⟩, ⟨6,7,8,-51⟩, ⟨7,8,3,-16⟩, ⟨8,12,1,-12⟩]

def area (s : Strip) : ℚ :=
  (s.right-s.left) * (s.slope*((s.left+s.right)/2)+s.intercept)

def rate : ℚ := (pieces.map area).sum

def direct (x : ℚ) : ℚ :=
  let g : ℚ := 12 * ((⌊8/x⌋ : ℤ) : ℚ) -
    ((List.range 4).map (fun k => max (0 : ℚ) (12 - ((k+1 : Nat) : ℚ)*x))).sum
  let t := max (0 : ℚ) (9-2*x)
  if x < 4 then g-7*(8-x)+5*(2+min 1 (8-2*x))-t
  else if x < 9/2 then g-3*x-6-t
  else if x < 16/3 then g+7*x-51-t
  else if x < 8 then g-7*(8-x)+5*min 1 (8-x)
  else g

def affineProbe (s : Strip) (l r : ℚ) : Bool :=
  [((2*l+r)/3), ((l+2*r)/3)].all (fun x => decide (direct x = s.slope*x+s.intercept))

def segmentChecks : Bool := pieces.all fun s =>
  if s.left < 16/3 ∧ (16/3 : ℚ) < s.right then
    affineProbe s s.left (16/3) && affineProbe s (16/3) s.right
  else affineProbe s s.left s.right

def minCharge (a : ℤ) (j r : ℕ) : ℤ :=
  ((List.range (r+1)).map fun (k : ℕ) =>
    Int.ofNat k*a + Int.ofNat k*(Int.ofNat k-1) - 5*Int.ofNat (min k j)).foldl min 0

def classChecks : Bool :=
  decide ((List.range 4).map (fun (j : ℕ) => minCharge ((4 : ℤ)-Int.ofNat j) j (j+1)) =
    [0, -2, -4, -6]) &&
  decide (([1,2,3,4] : List ℕ).map (fun (j : ℕ) => minCharge ((-1 : ℤ)-Int.ofNat j) j (j+2)) =
    [-7,-14,-21,-28])

def check : Bool := classChecks && segmentChecks

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem highClassChecks_pass : classChecks = true := by
  first
  | decide +kernel
  | norm_num [classChecks, minCharge]

private theorem highSegmentChecks_pass : segmentChecks = true := by
  have range_four : List.range 4 = ([0, 1, 2, 3] : List ℕ) := by decide +kernel
  first
  | (norm_num [segmentChecks, pieces, affineProbe, direct, range_four,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, max_def, min_def]; done)
  | norm_num [segmentChecks, pieces, affineProbe, direct, range_four,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, max_def, min_def,
      Rat.floor_def']

theorem check_pass : check = true := by
  simp only [check, highClassChecks_pass, highSegmentChecks_pass, Bool.true_and]
theorem areas_exact : pieces.map area =
    [-53/8, -33/8, -37/4, -63/4, 1, 13/2, -8] := by decide +kernel
theorem rate_exact : rate = -(145/4 : ℚ) := by decide +kernel

end KTheta.High
