import CollatzDeltaOne.Positive.Windows.Quadratic.Spacing
import CollatzDeltaOne.Positive.Windows.Fold.Window

/-!
Apply the quadratic spacing estimate at both widths used by the
reflected tree. Each row specifies its cutoff exponent, depth,
concentration parameter and upper bound for the multiplier.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Quadratic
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

private theorem valid {g K L : ℕ} (hg : 2 ≤ g) (hk : 2 ≤ K)
    (hw : (K+1)*((2*2^(2*g-3))^2+2) ≤ 12*L) : Fold.Valid g K L := by
  intro W he l hl S hs _
  have hev : ∃ r : ℕ, W = 2*r := by
    rcases he with rfl|rfl
    · refine ⟨2^(2*g-4), ?_⟩
      rw [← pow_succ', show 2*g-4+1 = 2*g-3 by omega]
    · exact ⟨_,rfl⟩
  have hh : W ≤ 2*2^(2*g-3) := by rcases he with rfl|rfl <;> omega
  exact mass hev hk ((Nat.mul_le_mul_left (K+1)
    (Nat.add_le_add_right (Nat.pow_le_pow_left hh 2) 2)).trans
      (hw.trans (Nat.mul_le_mul_left 12 hl))) S hs

theorem advance {j p r e : ℕ} (prev : Eighth.Stage j p)
    (fee : 100 * outsideFive r ≤ (2:ℝ)^e)
    (m g K : ℕ) (M : ℝ)
    (bounds : j+1 ≤ 8*r ∧ 8*e ≤ m+p ∧ 2 ≤ K ∧ 2 ≤ g ∧ g ≤ 109 ∧ 77 ≤ m ∧
      (K+1)*((2*2^(2*g-3))^2+2) ≤ 12*(2^m/7800000))
    (cost : 0 < M ∧ M ≤ 5^8 ∧ (5:ℝ)^(j+1) ≤ M^8 ∧
      Fold.price g K ≤ 917 / (1000 * M)) : Eighth.Stage (j+1) (m+p) := by
  obtain ⟨hr,he,hK,hg,htop,hm,hlen⟩ := bounds
  obtain ⟨hM,hmax,hpow,avg⟩ := cost
  exact Eighth.advance_from prev fee m M hr he hM hpow
    (Fold.attenuation_using (g := g) (K := K) (by omega) hM hmax hg htop hm
      (valid hg hK hlen) avg)

private theorem price2 : 100 * outsideFive 2 ≤ (2:ℝ)^47 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row9 : Eighth.Stage 9 381 :=
  advance Eighth.initial price2 77 11 6 (6114225 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row10 : Eighth.Stage 10 458 :=
  advance row9 price2 77 12 7 (7476745 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row11 : Eighth.Stage 11 535 :=
  advance row10 price2 77 13 8 (9142900 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row12 : Eighth.Stage 12 612 :=
  advance row11 price2 77 14 8 (11180340 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row13 : Eighth.Stage 13 691 :=
  advance row12 price2 79 15 9 (13671820 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row14 : Eighth.Stage 14 774 :=
  advance row13 price2 83 16 10 (16718510 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row15 : Eighth.Stage 15 862 :=
  advance row14 price2 88 17 12 (20444140 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row16 : Eighth.Stage 16 954 :=
  advance row15 price2 92 18 13 25
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem price3 : 100 * outsideFive 3 ≤ (2:ℝ)^87 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row17 : Eighth.Stage 17 1050 :=
  advance row16 price3 96 19 16 (30571125 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row18 : Eighth.Stage 18 1150 :=
  advance row17 price3 100 20 19 (37383725 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row19 : Eighth.Stage 19 1255 :=
  advance row18 price3 105 21 25 (45714500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row20 : Eighth.Stage 20 1364 :=
  advance row19 price3 109 22 34 (55901700 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row21 : Eighth.Stage 21 1478 :=
  advance row20 price3 114 23 57 (68359100 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row22 : Eighth.Stage 22 1596 :=
  advance row21 price3 118 25 5 (83592550 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row23 : Eighth.Stage 23 1718 :=
  advance row22 price3 122 26 5 (102220700 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row24 : Eighth.Stage 24 1845 :=
  advance row23 price3 127 27 6 125
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem price4 : 100 * outsideFive 4 ≤ (2:ℝ)^127 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row25 : Eighth.Stage 25 1976 :=
  advance row24 price4 131 28 6 (152855625 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row26 : Eighth.Stage 26 2111 :=
  advance row25 price4 135 29 7 (186918625 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row27 : Eighth.Stage 27 2250 :=
  advance row26 price4 139 30 7 (228572500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row28 : Eighth.Stage 28 2393 :=
  advance row27 price4 143 31 8 (279508500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row29 : Eighth.Stage 29 2540 :=
  advance row28 price4 147 32 9 (341795500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row30 : Eighth.Stage 30 2691 :=
  advance row29 price4 151 33 10 (417962750 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row31 : Eighth.Stage 31 2846 :=
  advance row30 price4 155 34 11 (511103500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row32 : Eighth.Stage 32 3006 :=
  advance row31 price4 160 35 12 625
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem price5 : 100 * outsideFive 5 ≤ (2:ℝ)^167 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row33 : Eighth.Stage 33 3170 :=
  advance row32 price5 164 36 15 (764278125 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row34 : Eighth.Stage 34 3338 :=
  advance row33 price5 168 37 17 (934593125 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row35 : Eighth.Stage 35 3510 :=
  advance row34 price5 172 38 22 (1142862500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row36 : Eighth.Stage 36 3687 :=
  advance row35 price5 177 39 29 (1397542500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row37 : Eighth.Stage 37 3868 :=
  advance row36 price5 181 40 44 (1708977500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row38 : Eighth.Stage 38 4054 :=
  advance row37 price5 186 41 90 (2089813750 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row39 : Eighth.Stage 39 4244 :=
  advance row38 price5 190 43 5 (2555517500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row40 : Eighth.Stage 40 4439 :=
  advance row39 price5 195 44 6 3125
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem price6 : 100 * outsideFive 6 ≤ (2:ℝ)^207 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row41 : Eighth.Stage 41 4638 :=
  advance row40 price6 199 45 6 (3821390625 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row42 : Eighth.Stage 42 4841 :=
  advance row41 price6 203 46 6 (4672965625 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row43 : Eighth.Stage 43 5048 :=
  advance row42 price6 207 47 7 (5714312500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row44 : Eighth.Stage 44 5259 :=
  advance row43 price6 211 48 8 (6987712500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row45 : Eighth.Stage 45 5474 :=
  advance row44 price6 215 49 8 (8544887500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row46 : Eighth.Stage 46 5693 :=
  advance row45 price6 219 50 9 (10449068750 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row47 : Eighth.Stage 47 5916 :=
  advance row46 price6 223 51 10 (12777587500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row48 : Eighth.Stage 48 6144 :=
  advance row47 price6 228 52 12 15625
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem price7 : 100 * outsideFive 7 ≤ (2:ℝ)^247 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row49 : Eighth.Stage 49 6376 :=
  advance row48 price7 232 53 14 (19106953125 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row50 : Eighth.Stage 50 6612 :=
  advance row49 price7 236 54 16 (23364828125 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row51 : Eighth.Stage 51 6852 :=
  advance row50 price7 240 55 20 (28571562500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row52 : Eighth.Stage 52 7097 :=
  advance row51 price7 245 56 25 (34938562500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row53 : Eighth.Stage 53 7346 :=
  advance row52 price7 249 57 36 (42724437500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row54 : Eighth.Stage 54 7600 :=
  advance row53 price7 254 58 62 (52245343750 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row55 : Eighth.Stage 55 7858 :=
  advance row54 price7 258 60 5 (63887937500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row56 : Eighth.Stage 56 8120 :=
  advance row55 price7 262 61 5 78125
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem price8 : 100 * outsideFive 8 ≤ (2:ℝ)^287 := by
  norm_num [outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

private theorem row57 : Eighth.Stage 57 8387 :=
  advance row56 price8 267 62 6 (95534765625 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row58 : Eighth.Stage 58 8658 :=
  advance row57 price8 271 63 6 (116824140625 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row59 : Eighth.Stage 59 8933 :=
  advance row58 price8 275 64 7 (142857812500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row60 : Eighth.Stage 60 9212 :=
  advance row59 price8 279 65 7 (174692812500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row61 : Eighth.Stage 61 9495 :=
  advance row60 price8 283 66 8 (213622187500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row62 : Eighth.Stage 62 9782 :=
  advance row61 price8 287 67 9 (261226718750 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row63 : Eighth.Stage 63 10073 :=
  advance row62 price8 291 68 10 (319439687500 / 1000000)
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

private theorem row64 : Eighth.Stage 64 10368 :=
  advance row63 price8 295 69 11 390625
    (by decide) (by norm_num [Fold.price, meanCost, Fold.charge])

theorem order8 : Staged.Bound 8 1296 := Eighth.finish row64 (by decide)

#print axioms order8
end CollatzDeltaOne.Positive.Windows.Quadratic
end
