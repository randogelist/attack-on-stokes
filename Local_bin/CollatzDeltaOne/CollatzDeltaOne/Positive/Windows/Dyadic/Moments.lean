import CollatzDeltaOne.Positive.Windows.Dyadic.Induction

/-!
Use the previous order for small weights. The 56 advances carry
a combined cost of 3965 eighths of a bit above the normalization
of the Fourier coefficient, rounded up to 496 bits at order eight.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Dyadic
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


private theorem price2 : outsideFive 2 ≤ (2:ℝ)^39 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row9 : Eighth.Stage 9 344 :=
  advance Eighth.initial price2 40 7 (6114225 / 1000000)
    (by decide) (by norm_num)

private theorem row10 : Eighth.Stage 10 384 :=
  advance row9 price2 40 7 (7476745 / 1000000)
    (by decide) (by norm_num)

private theorem row11 : Eighth.Stage 11 424 :=
  advance row10 price2 40 8 (9142900 / 1000000)
    (by decide) (by norm_num)

private theorem row12 : Eighth.Stage 12 464 :=
  advance row11 price2 40 8 (11180340 / 1000000)
    (by decide) (by norm_num)

private theorem row13 : Eighth.Stage 13 504 :=
  advance row12 price2 40 8 (13671820 / 1000000)
    (by decide) (by norm_num)

private theorem row14 : Eighth.Stage 14 544 :=
  advance row13 price2 40 9 (16718510 / 1000000)
    (by decide) (by norm_num)

private theorem row15 : Eighth.Stage 15 584 :=
  advance row14 price2 40 9 (20444140 / 1000000)
    (by decide) (by norm_num)

private theorem row16 : Eighth.Stage 16 624 :=
  advance row15 price2 40 9 (25000000 / 1000000)
    (by decide) (by norm_num)

private theorem price3 : outsideFive 3 ≤ (2:ℝ)^57 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row17 : Eighth.Stage 17 664 :=
  advance row16 price3 40 9 (30571125 / 1000000)
    (by decide) (by norm_num)

private theorem row18 : Eighth.Stage 18 707 :=
  advance row17 price3 43 10 (37383725 / 1000000)
    (by decide) (by norm_num)

private theorem row19 : Eighth.Stage 19 750 :=
  advance row18 price3 43 10 (45714500 / 1000000)
    (by decide) (by norm_num)

private theorem row20 : Eighth.Stage 20 793 :=
  advance row19 price3 43 10 (55901700 / 1000000)
    (by decide) (by norm_num)

private theorem row21 : Eighth.Stage 21 840 :=
  advance row20 price3 47 11 (68359100 / 1000000)
    (by decide) (by norm_num)

private theorem row22 : Eighth.Stage 22 887 :=
  advance row21 price3 47 11 (83592550 / 1000000)
    (by decide) (by norm_num)

private theorem row23 : Eighth.Stage 23 934 :=
  advance row22 price3 47 11 (102220700 / 1000000)
    (by decide) (by norm_num)

private theorem row24 : Eighth.Stage 24 985 :=
  advance row23 price3 51 12 (125000000 / 1000000)
    (by decide) (by norm_num)

private theorem price4 : outsideFive 4 ≤ (2:ℝ)^76 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row25 : Eighth.Stage 25 1036 :=
  advance row24 price4 51 12 (152855625 / 1000000)
    (by decide) (by norm_num)

private theorem row26 : Eighth.Stage 26 1087 :=
  advance row25 price4 51 12 (186918625 / 1000000)
    (by decide) (by norm_num)

private theorem row27 : Eighth.Stage 27 1142 :=
  advance row26 price4 55 13 (228572500 / 1000000)
    (by decide) (by norm_num)

private theorem row28 : Eighth.Stage 28 1197 :=
  advance row27 price4 55 13 (279508500 / 1000000)
    (by decide) (by norm_num)

private theorem row29 : Eighth.Stage 29 1252 :=
  advance row28 price4 55 13 (341795500 / 1000000)
    (by decide) (by norm_num)

private theorem row30 : Eighth.Stage 30 1307 :=
  advance row29 price4 55 13 (417962750 / 1000000)
    (by decide) (by norm_num)

private theorem row31 : Eighth.Stage 31 1366 :=
  advance row30 price4 59 14 (511103500 / 1000000)
    (by decide) (by norm_num)

private theorem row32 : Eighth.Stage 32 1425 :=
  advance row31 price4 59 14 (625000000 / 1000000)
    (by decide) (by norm_num)

private theorem price5 : outsideFive 5 ≤ (2:ℝ)^95 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row33 : Eighth.Stage 33 1484 :=
  advance row32 price5 59 14 (764278125 / 1000000)
    (by decide) (by norm_num)

private theorem row34 : Eighth.Stage 34 1547 :=
  advance row33 price5 63 15 (934593125 / 1000000)
    (by decide) (by norm_num)

private theorem row35 : Eighth.Stage 35 1610 :=
  advance row34 price5 63 15 (1142862500 / 1000000)
    (by decide) (by norm_num)

private theorem row36 : Eighth.Stage 36 1673 :=
  advance row35 price5 63 15 (1397542500 / 1000000)
    (by decide) (by norm_num)

private theorem row37 : Eighth.Stage 37 1740 :=
  advance row36 price5 67 16 (1708977500 / 1000000)
    (by decide) (by norm_num)

private theorem row38 : Eighth.Stage 38 1807 :=
  advance row37 price5 67 16 (2089813750 / 1000000)
    (by decide) (by norm_num)

private theorem row39 : Eighth.Stage 39 1874 :=
  advance row38 price5 67 16 (2555517500 / 1000000)
    (by decide) (by norm_num)

private theorem row40 : Eighth.Stage 40 1945 :=
  advance row39 price5 71 17 (3125000000 / 1000000)
    (by decide) (by norm_num)

private theorem price6 : outsideFive 6 ≤ (2:ℝ)^114 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row41 : Eighth.Stage 41 2016 :=
  advance row40 price6 71 17 (3821390625 / 1000000)
    (by decide) (by norm_num)

private theorem row42 : Eighth.Stage 42 2087 :=
  advance row41 price6 71 17 (4672965625 / 1000000)
    (by decide) (by norm_num)

private theorem row43 : Eighth.Stage 43 2158 :=
  advance row42 price6 71 17 (5714312500 / 1000000)
    (by decide) (by norm_num)

private theorem row44 : Eighth.Stage 44 2233 :=
  advance row43 price6 75 18 (6987712500 / 1000000)
    (by decide) (by norm_num)

private theorem row45 : Eighth.Stage 45 2308 :=
  advance row44 price6 75 18 (8544887500 / 1000000)
    (by decide) (by norm_num)

private theorem row46 : Eighth.Stage 46 2383 :=
  advance row45 price6 75 18 (10449068750 / 1000000)
    (by decide) (by norm_num)

private theorem row47 : Eighth.Stage 47 2462 :=
  advance row46 price6 79 19 (12777587500 / 1000000)
    (by decide) (by norm_num)

private theorem row48 : Eighth.Stage 48 2541 :=
  advance row47 price6 79 19 (15625000000 / 1000000)
    (by decide) (by norm_num)

private theorem price7 : outsideFive 7 ≤ (2:ℝ)^133 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row49 : Eighth.Stage 49 2620 :=
  advance row48 price7 79 19 (19106953125 / 1000000)
    (by decide) (by norm_num)

private theorem row50 : Eighth.Stage 50 2703 :=
  advance row49 price7 83 20 (23364828125 / 1000000)
    (by decide) (by norm_num)

private theorem row51 : Eighth.Stage 51 2786 :=
  advance row50 price7 83 20 (28571562500 / 1000000)
    (by decide) (by norm_num)

private theorem row52 : Eighth.Stage 52 2869 :=
  advance row51 price7 83 20 (34938562500 / 1000000)
    (by decide) (by norm_num)

private theorem row53 : Eighth.Stage 53 2952 :=
  advance row52 price7 83 20 (42724437500 / 1000000)
    (by decide) (by norm_num)

private theorem row54 : Eighth.Stage 54 3039 :=
  advance row53 price7 87 21 (52245343750 / 1000000)
    (by decide) (by norm_num)

private theorem row55 : Eighth.Stage 55 3126 :=
  advance row54 price7 87 21 (63887937500 / 1000000)
    (by decide) (by norm_num)

private theorem row56 : Eighth.Stage 56 3213 :=
  advance row55 price7 87 21 (78125000000 / 1000000)
    (by decide) (by norm_num)

private theorem price8 : outsideFive 8 ≤ (2:ℝ)^153 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row57 : Eighth.Stage 57 3304 :=
  advance row56 price8 91 22 (95534765625 / 1000000)
    (by decide) (by norm_num)

private theorem row58 : Eighth.Stage 58 3395 :=
  advance row57 price8 91 22 (116824140625 / 1000000)
    (by decide) (by norm_num)

private theorem row59 : Eighth.Stage 59 3486 :=
  advance row58 price8 91 22 (142857812500 / 1000000)
    (by decide) (by norm_num)

private theorem row60 : Eighth.Stage 60 3581 :=
  advance row59 price8 95 23 (174692812500 / 1000000)
    (by decide) (by norm_num)

private theorem row61 : Eighth.Stage 61 3676 :=
  advance row60 price8 95 23 (213622187500 / 1000000)
    (by decide) (by norm_num)

private theorem row62 : Eighth.Stage 62 3771 :=
  advance row61 price8 95 23 (261226718750 / 1000000)
    (by decide) (by norm_num)

private theorem row63 : Eighth.Stage 63 3866 :=
  advance row62 price8 95 23 (319439687500 / 1000000)
    (by decide) (by norm_num)

private theorem row64 : Eighth.Stage 64 3965 :=
  advance row63 price8 99 24 (390625000000 / 1000000)
    (by decide) (by norm_num)

theorem order8 : Staged.Bound 8 496 := Eighth.finish row64 (by decide)

#print axioms order8
end CollatzDeltaOne.Positive.Windows.Dyadic
end
