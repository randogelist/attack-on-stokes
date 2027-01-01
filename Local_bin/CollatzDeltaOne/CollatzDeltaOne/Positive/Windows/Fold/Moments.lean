import CollatzDeltaOne.Positive.Windows.Fold.Window

/-!
Each row gives the cutoff exponent m, window depth g, spacing
parameter K and a rational upper bound for 5^(j/8). Lean checks
the window length, the multiplier and the average cost on each row.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Fold
open CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open CollatzDeltaOne.Positive.Trimmed.Optimized
open Filter Topology
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Effective

private theorem price2 : 100 * outsideFive 2 ≤ (2:ℝ)^47 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row9 : Eighth.Stage 9 381 :=
  advance Eighth.initial price2 77 11 6 (6114225 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row10 : Eighth.Stage 10 458 :=
  advance row9 price2 77 12 7 (7476745 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row11 : Eighth.Stage 11 535 :=
  advance row10 price2 77 13 8 (9142900 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row12 : Eighth.Stage 12 615 :=
  advance row11 price2 80 14 8 (11180340 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row13 : Eighth.Stage 13 699 :=
  advance row12 price2 84 15 9 (13671820 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row14 : Eighth.Stage 14 787 :=
  advance row13 price2 88 16 10 (16718510 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row15 : Eighth.Stage 15 880 :=
  advance row14 price2 93 17 12 (20444140 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row16 : Eighth.Stage 16 977 :=
  advance row15 price2 97 18 13 25
    (by decide) (by norm_num [price, meanCost, charge])

private theorem price3 : 100 * outsideFive 3 ≤ (2:ℝ)^87 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row17 : Eighth.Stage 17 1079 :=
  advance row16 price3 102 19 16 (30571125 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row18 : Eighth.Stage 18 1185 :=
  advance row17 price3 106 20 19 (37383725 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row19 : Eighth.Stage 19 1295 :=
  advance row18 price3 110 22 4 (45714500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row20 : Eighth.Stage 20 1409 :=
  advance row19 price3 114 23 5 (55901700 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row21 : Eighth.Stage 21 1527 :=
  advance row20 price3 118 24 5 (68359100 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row22 : Eighth.Stage 22 1649 :=
  advance row21 price3 122 25 5 (83592550 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row23 : Eighth.Stage 23 1775 :=
  advance row22 price3 126 26 5 (102220700 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row24 : Eighth.Stage 24 1906 :=
  advance row23 price3 131 27 6 125
    (by decide) (by norm_num [price, meanCost, charge])

private theorem price4 : 100 * outsideFive 4 ≤ (2:ℝ)^127 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row25 : Eighth.Stage 25 2041 :=
  advance row24 price4 135 28 6 (152855625 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row26 : Eighth.Stage 26 2180 :=
  advance row25 price4 139 29 7 (186918625 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row27 : Eighth.Stage 27 2323 :=
  advance row26 price4 143 30 7 (228572500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row28 : Eighth.Stage 28 2471 :=
  advance row27 price4 148 31 8 (279508500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row29 : Eighth.Stage 29 2623 :=
  advance row28 price4 152 32 9 (341795500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row30 : Eighth.Stage 30 2779 :=
  advance row29 price4 156 33 10 (417962750 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row31 : Eighth.Stage 31 2940 :=
  advance row30 price4 161 34 11 (511103500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row32 : Eighth.Stage 32 3105 :=
  advance row31 price4 165 35 12 625
    (by decide) (by norm_num [price, meanCost, charge])

private theorem price5 : 100 * outsideFive 5 ≤ (2:ℝ)^167 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row33 : Eighth.Stage 33 3275 :=
  advance row32 price5 170 36 15 (764278125 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row34 : Eighth.Stage 34 3449 :=
  advance row33 price5 174 37 17 (934593125 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row35 : Eighth.Stage 35 3627 :=
  advance row34 price5 178 39 4 (1142862500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row36 : Eighth.Stage 36 3809 :=
  advance row35 price5 182 40 4 (1397542500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row37 : Eighth.Stage 37 3995 :=
  advance row36 price5 186 41 5 (1708977500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row38 : Eighth.Stage 38 4185 :=
  advance row37 price5 190 42 5 (2089813750 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row39 : Eighth.Stage 39 4379 :=
  advance row38 price5 194 43 5 (2555517500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row40 : Eighth.Stage 40 4578 :=
  advance row39 price5 199 44 6 3125
    (by decide) (by norm_num [price, meanCost, charge])

private theorem price6 : 100 * outsideFive 6 ≤ (2:ℝ)^207 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row41 : Eighth.Stage 41 4781 :=
  advance row40 price6 203 45 6 (3821390625 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row42 : Eighth.Stage 42 4988 :=
  advance row41 price6 207 46 6 (4672965625 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row43 : Eighth.Stage 43 5199 :=
  advance row42 price6 211 47 7 (5714312500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row44 : Eighth.Stage 44 5415 :=
  advance row43 price6 216 48 8 (6987712500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row45 : Eighth.Stage 45 5635 :=
  advance row44 price6 220 49 8 (8544887500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row46 : Eighth.Stage 46 5859 :=
  advance row45 price6 224 50 9 (10449068750 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row47 : Eighth.Stage 47 6087 :=
  advance row46 price6 228 51 10 (12777587500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row48 : Eighth.Stage 48 6320 :=
  advance row47 price6 233 52 12 15625
    (by decide) (by norm_num [price, meanCost, charge])

private theorem price7 : 100 * outsideFive 7 ≤ (2:ℝ)^247 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row49 : Eighth.Stage 49 6557 :=
  advance row48 price7 237 53 14 (19106953125 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row50 : Eighth.Stage 50 6799 :=
  advance row49 price7 242 54 16 (23364828125 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row51 : Eighth.Stage 51 7045 :=
  advance row50 price7 246 55 20 (28571562500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row52 : Eighth.Stage 52 7295 :=
  advance row51 price7 250 57 4 (34938562500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row53 : Eighth.Stage 53 7549 :=
  advance row52 price7 254 58 5 (42724437500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row54 : Eighth.Stage 54 7807 :=
  advance row53 price7 258 59 5 (52245343750 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row55 : Eighth.Stage 55 8069 :=
  advance row54 price7 262 60 5 (63887937500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row56 : Eighth.Stage 56 8335 :=
  advance row55 price7 266 61 5 78125
    (by decide) (by norm_num [price, meanCost, charge])

private theorem price8 : 100 * outsideFive 8 ≤ (2:ℝ)^287 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row57 : Eighth.Stage 57 8606 :=
  advance row56 price8 271 62 6 (95534765625 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row58 : Eighth.Stage 58 8881 :=
  advance row57 price8 275 63 6 (116824140625 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row59 : Eighth.Stage 59 9160 :=
  advance row58 price8 279 64 7 (142857812500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row60 : Eighth.Stage 60 9443 :=
  advance row59 price8 283 65 7 (174692812500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row61 : Eighth.Stage 61 9731 :=
  advance row60 price8 288 66 8 (213622187500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row62 : Eighth.Stage 62 10023 :=
  advance row61 price8 292 67 9 (261226718750 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row63 : Eighth.Stage 63 10319 :=
  advance row62 price8 296 68 10 (319439687500 / 1000000)
    (by decide) (by norm_num [price, meanCost, charge])

private theorem row64 : Eighth.Stage 64 10620 :=
  advance row63 price8 301 69 11 390625
    (by decide) (by norm_num [price, meanCost, charge])

theorem order8 : Staged.Bound 8 1328 := Eighth.finish row64 (by decide)

#print axioms order8
end CollatzDeltaOne.Positive.Windows.Fold
end
