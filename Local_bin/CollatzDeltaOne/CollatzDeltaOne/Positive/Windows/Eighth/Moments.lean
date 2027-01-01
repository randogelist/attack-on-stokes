import CollatzDeltaOne.Positive.Windows.Eighth.Stage

/-!
Each row gives the cutoff exponent m, window depth g, spacing
parameter K and a rational upper bound for 5^(j/8). Lean checks
the window length, the multiplier and the average cost on each row.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Eighth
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

private theorem row9 : Stage 9 381 :=
  advance initial price2 77 13 6 (6114225 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row10 : Stage 10 460 :=
  advance row9 price2 79 14 6 (7476745 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row11 : Stage 11 543 :=
  advance row10 price2 83 15 7 (9142900 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row12 : Stage 12 631 :=
  advance row11 price2 88 16 8 (11180340 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row13 : Stage 13 723 :=
  advance row12 price2 92 17 9 (13671820 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row14 : Stage 14 819 :=
  advance row13 price2 96 18 10 (16718510 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row15 : Stage 15 920 :=
  advance row14 price2 101 19 11 (20444140 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row16 : Stage 16 1025 :=
  advance row15 price2 105 20 13 25
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem price3 : 100 * outsideFive 3 ≤ (2:ℝ)^87 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row17 : Stage 17 1135 :=
  advance row16 price3 110 21 16 (30571125 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row18 : Stage 18 1249 :=
  advance row17 price3 114 22 20 (37383725 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row19 : Stage 19 1367 :=
  advance row18 price3 118 24 4 (45714500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row20 : Stage 20 1489 :=
  advance row19 price3 122 25 5 (55901700 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row21 : Stage 21 1615 :=
  advance row20 price3 126 26 5 (68359100 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row22 : Stage 22 1745 :=
  advance row21 price3 130 27 5 (83592550 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row23 : Stage 23 1880 :=
  advance row22 price3 135 28 6 (102220700 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row24 : Stage 24 2019 :=
  advance row23 price3 139 29 6 125
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem price4 : 100 * outsideFive 4 ≤ (2:ℝ)^127 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row25 : Stage 25 2162 :=
  advance row24 price4 143 30 7 (152855625 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row26 : Stage 26 2310 :=
  advance row25 price4 148 31 8 (186918625 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row27 : Stage 27 2462 :=
  advance row26 price4 152 32 9 (228572500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row28 : Stage 28 2618 :=
  advance row27 price4 156 33 10 (279508500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row29 : Stage 29 2779 :=
  advance row28 price4 161 34 11 (341795500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row30 : Stage 30 2944 :=
  advance row29 price4 165 35 13 (417962750 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row31 : Stage 31 3114 :=
  advance row30 price4 170 36 16 (511103500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row32 : Stage 32 3288 :=
  advance row31 price4 174 37 20 625
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem price5 : 100 * outsideFive 5 ≤ (2:ℝ)^167 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row33 : Stage 33 3466 :=
  advance row32 price5 178 39 4 (764278125 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row34 : Stage 34 3648 :=
  advance row33 price5 182 40 5 (934593125 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row35 : Stage 35 3834 :=
  advance row34 price5 186 41 5 (1142862500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row36 : Stage 36 4024 :=
  advance row35 price5 190 42 5 (1397542500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row37 : Stage 37 4219 :=
  advance row36 price5 195 43 6 (1708977500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row38 : Stage 38 4418 :=
  advance row37 price5 199 44 6 (2089813750 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row39 : Stage 39 4621 :=
  advance row38 price5 203 45 7 (2555517500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row40 : Stage 40 4829 :=
  advance row39 price5 208 46 8 3125
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem price6 : 100 * outsideFive 6 ≤ (2:ℝ)^207 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row41 : Stage 41 5041 :=
  advance row40 price6 212 47 9 (3821390625 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row42 : Stage 42 5257 :=
  advance row41 price6 216 48 10 (4672965625 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row43 : Stage 43 5478 :=
  advance row42 price6 221 49 11 (5714312500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row44 : Stage 44 5703 :=
  advance row43 price6 225 50 13 (6987712500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row45 : Stage 45 5933 :=
  advance row44 price6 230 51 16 (8544887500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row46 : Stage 46 6167 :=
  advance row45 price6 234 52 20 (10449068750 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row47 : Stage 47 6405 :=
  advance row46 price6 238 54 4 (12777587500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row48 : Stage 48 6647 :=
  advance row47 price6 242 55 5 15625
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem price7 : 100 * outsideFive 7 ≤ (2:ℝ)^247 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row49 : Stage 49 6893 :=
  advance row48 price7 246 56 5 (19106953125 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row50 : Stage 50 7143 :=
  advance row49 price7 250 57 5 (23364828125 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row51 : Stage 51 7398 :=
  advance row50 price7 255 58 6 (28571562500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row52 : Stage 52 7657 :=
  advance row51 price7 259 59 6 (34938562500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row53 : Stage 53 7920 :=
  advance row52 price7 263 60 7 (42724437500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row54 : Stage 54 8188 :=
  advance row53 price7 268 61 8 (52245343750 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row55 : Stage 55 8460 :=
  advance row54 price7 272 62 8 (63887937500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row56 : Stage 56 8736 :=
  advance row55 price7 276 63 10 78125
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem price8 : 100 * outsideFive 8 ≤ (2:ℝ)^287 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row57 : Stage 57 9017 :=
  advance row56 price8 281 64 11 (95534765625 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row58 : Stage 58 9302 :=
  advance row57 price8 285 65 13 (116824140625 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row59 : Stage 59 9592 :=
  advance row58 price8 290 66 15 (142857812500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row60 : Stage 60 9886 :=
  advance row59 price8 294 67 19 (174692812500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row61 : Stage 61 10184 :=
  advance row60 price8 298 69 4 (213622187500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row62 : Stage 62 10486 :=
  advance row61 price8 302 70 5 (261226718750 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row63 : Stage 63 10792 :=
  advance row62 price8 306 71 5 (319439687500 / 1000000)
    (by decide) (by norm_num [Peak.peakCost, averageCost])

private theorem row64 : Stage 64 11102 :=
  advance row63 price8 310 72 5 390625
    (by decide) (by norm_num [Peak.peakCost, averageCost])

theorem order8 : Staged.Bound 8 1388 := finish row64 (by decide)

#print axioms order8
end CollatzDeltaOne.Positive.Windows.Eighth
end
