import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T7_10

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        1376965*v +
        815291*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1000099*v^3 +
        3458082*u*v^2 +
        2529051*u^2*v +
        529032*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 2*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        815291*v +
        534454*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1058065*v^3 +
        2232240*u*v^2 +
        1283823*u^2*v +
        224139*u^3) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 4*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 7 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        1068909*v +
        788072*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1793119*v^3 +
        2933733*u*v^2 +
        1162131*u^2*v +
        136008*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ (29 / 16)) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 16*w - 28
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 29 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        3152291*v +
        2871454*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        8704575*v^3 +
        14048013*u*v^2 +
        6052281*u^2*v +
        823334*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (29 / 16) ≤ w) (hr : w ≤ (117 / 64)) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 64*w - 116
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 117 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        11485819*v +
        11204982*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        52693439*v^3 +
        100763853*u*v^2 +
        61101201*u^2*v +
        13145278*u^3) / 65536 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (117 / 64) ≤ w) (hr : w ≤ (59 / 32)) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 64*w - 117
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 118 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        11204982*v +
        10924145*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        13145278*v^3 +
        17770467*u*v^2 +
        14102385*u^2*v +
        9591687*u^3) / 65536 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (59 / 32) ≤ w) (hr : w ≤ (15 / 8)) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 32*w - 59
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 60 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        5462072*v +
        5181235*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1198960*v^3 +
        7265049*u*v^2 +
        20103597*u^2*v +
        14151999*u^3) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (15 / 8) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 8*w - 15
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 16 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        1295308*v +
        1014471*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        221124*v^3 +
        2060397*u*v^2 +
        5835885*u^2*v +
        4111103*u^3) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (9 / 4)) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 4*w - 8
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        507235*v +
        226398*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        513887*v^3 +
        3166017*u*v^2 +
        6151341*u^2*v +
        3613702*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        20161105187*v^3 +
        280329573182*u*v^2 +
        454991277717*u^2*v +
        197085495355*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        49271373838*v^3 +
        215946725688*u*v^2 +
        245682833675*u^2*v +
        83532853091*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        83532853091*v^3 +
        260430010469*u*v^2 +
        170979932109*u^2*v +
        30285744859*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        237313*v^2 +
        720092*u*v +
        443253*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1095527*v^4 +
        4842341*u*v^3 +
        8596739*u^2*v^2 +
        7261061*u^3*v +
        2430899*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : 5 ≤ w) (hr : w ≤ 6) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (1 +
        443253*v^2 +
        1052920*u*v +
        570141*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2430899*v^4 +
        12186131*u*v^3 +
        23371949*u^2*v^2 +
        20200651*u^3*v +
        6603697*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_14 (w : ℝ) (hl : 6 ≤ w) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 1*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 19763) (by norm_num)
  · calc
      0 < (196973634132 +
        391622467316*u +
        226545201596*u^2 +
        36202970128*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  rcases le_total w ((15 / 8) : ℝ) with l0 | r0
  · rcases le_total w ((7 / 4) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((117 / 64) : ℝ) with l2 | r2
      · rcases le_total w ((29 / 16) : ℝ) with l3 | r3
        · exact checkcap_3 w r1 l3
        · exact checkcap_4 w r3 l2
      · rcases le_total w ((59 / 32) : ℝ) with l3 | r3
        · exact checkcap_5 w r2 l3
        · exact checkcap_6 w r3 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · rcases le_total w ((9 / 4) : ℝ) with l2 | r2
      · rcases le_total w (2 : ℝ) with l3 | r3
        · exact checkcap_7 w r0 l3
        · exact checkcap_8 w r3 l2
      · rcases le_total w ((5 / 2) : ℝ) with l3 | r3
        · exact checkcap_9 w r2 l3
        · exact checkcap_10 w r3 l1
    · rcases le_total w (5 : ℝ) with l2 | r2
      · rcases le_total w (4 : ℝ) with l3 | r3
        · exact checkcap_11 w r1 l3
        · exact checkcap_12 w r3 l2
      · rcases le_total w (6 : ℝ) with l3 | r3
        · exact checkcap_13 w r2 l3
        · exact checkcap_14 w r3

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (49 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  let u : ℝ := 200*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 49 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (49 +
        137696599*v +
        123935586*u) / 4900 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (117649 +
        199999999*v^3 +
        224914649997*u*v^2 +
        282742039197*u^2*v +
        71497140858*u^3) / 235298000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (49 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (49 / 200) ≤ w) (hr : w ≤ (149 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 49
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 149 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (10000 +
        123935586*v^2 +
        219787472*u*v +
        96840036*u^2) / 1000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (100000000 +
        71497140858*v^4 +
        146701590732*u*v^3 +
        105693632048*u^2*v^2 +
        31343555332*u^3*v +
        3324748158*u^4) / 200000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (149 / 200) ≤ w) (hr : w ≤ (199 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 149
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 199 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (2500 +
        193680073*v^2 +
        361252746*u*v +
        168066748*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        6649496317*v^4 +
        8553422568*u*v^3 +
        1569017302*u^2*v^2 +
        64252168*u^3*v +
        707957992*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (199 / 200) ≤ w) (hr : w ≤ (249 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 199
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 249 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (2500 +
        168066748*v^2 +
        311014246*u*v +
        143441573*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        707957992*v^4 +
        5599411768*u*v^3 +
        18174496102*u^2*v^2 +
        19606276368*u^3*v +
        6632030917*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (249 / 200) ≤ w) (hr : w ≤ (349 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 349 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (10000 +
        71720786*v^2 +
        119310472*u*v +
        48577836*u^2) / 1000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (100000000 +
        3316015458*v^4 +
        20185909132*u*v^3 +
        38957339648*u^2*v^2 +
        24456513732*u^3*v +
        4839442758*u^4) / 200000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (349 / 200) ≤ w) (hr : w ≤ (399 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 349
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 399 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (2500 +
        97155673*v^2 +
        172156546*u*v +
        75494948*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        9678885517*v^4 +
        33616799368*u*v^3 +
        40089312502*u^2*v^2 +
        18973018968*u^3*v +
        3130417192*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (399 / 200) ≤ w) (hr : w ≤ (53 / 25)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 399
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 424 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (625 +
        301979795*v^2 +
        561626290*u*v +
        260140570*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        50086675087*v^4 +
        148735898748*u*v^3 +
        153498680722*u^2*v^2 +
        65465240548*u^3*v +
        10924580362*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (53 / 25) ≤ w) (hr : w ≤ (449 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 424
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 449 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (625 +
        260140570*v^2 +
        478935990*u*v +
        219289495*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        10924580362*v^4 +
        21931402348*u*v^3 +
        22897166122*u^2*v^2 +
        29262509148*u^3*v +
        17680961887*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (449 / 200) ≤ w) (hr : w ≤ (549 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 449
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 549 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (10000 +
        27411186*v^2 +
        34643872*u*v +
        8220836*u^2) / 1000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (100000000 +
        552530058*v^4 +
        7392787532*u*v^3 +
        39460887248*u^2*v^2 +
        72552032132*u^3*v +
        42401777358*u^4) / 200000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (549 / 200) ≤ w) (hr : w ≤ (287 / 100)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 549
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 574 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 19763) (by norm_num)
  · calc
      0 < (625 +
        65766695*v^2 +
        95128990*u*v +
        29856370*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        1356856875487*v^4 +
        6203868120348*u*v^3 +
        10622894018122*u^2*v^2 +
        8073351177148*u^3*v +
        2297777200762*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (287 / 100) ≤ w) (hr : w ≤ (599 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 574
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 599 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 19763) (by norm_num)
  · calc
      0 < (15625 +
        722684330826191*v^3 +
        4510561709106673*u*v^2 +
        5967127551469773*u^2*v +
        2214604636204916*u^3) / 7812500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (599 / 200) ≤ w) (hr : w ≤ (649 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 599
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 649 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 19763) (by norm_num)
  · calc
      0 < (125000 +
        2214604636204916*v^3 +
        7997186622904698*u*v^2 +
        6231041396322148*u^2*v +
        731295113747366*u^3) / 62500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (649 / 200) ≤ w) (hr : w ≤ (699 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 649
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 699 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (2500 +
        589127236*v^2 +
        2704005772*u*v +
        2065471036*u^2) / 50000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        47164245932962*v^4 +
        116198270549248*u*v^3 +
        88525581494972*u^2*v^2 +
        20933678574048*u^3*v +
        1565640445362*u^4) / 10000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (699 / 200) ≤ w) (hr : w ≤ (2821 / 800)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 800*w - 2796
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2821 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (625 +
        33047536591*v^2 +
        68948945782*u*v +
        35889057316*u^2) / 200000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        400803954012927*v^4 +
        1133740078688508*u*v^3 +
        1136870065767962*u^2*v^2 +
        477892920772108*u^3*v +
        73966699601602*u^4) / 160000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (2821 / 800) ≤ w) (hr : w ≤ (1423 / 400)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 800*w - 2821
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2846 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (625 +
        35889057316*v^2 +
        74607283482*u*v +
        38705874291*u^2) / 200000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        73966699601602*v^4 +
        113840676040708*u*v^3 +
        44713331573762*u^2*v^2 +
        45959522369308*u^3*v +
        41127887156527*u^4) / 160000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : (1423 / 400) ≤ w) (hr : w ≤ (181 / 50)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 400*w - 1423
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1448 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (625 +
        9676468572*v^2 +
        20755169694*u*v +
        11066349247*u^2) / 50000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        2570492947282*v^4 +
        25100975071228*u*v^3 +
        98280489381242*u^2*v^2 +
        132649509650428*u^3*v +
        56907222315007*u^4) / 10000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (181 / 50) ≤ w) (hr : w ≤ (749 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 724
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 749 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (625 +
        2766587311*v^2 +
        6221939022*u*v +
        3442999836*u^2) / 12500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        3556701394687*v^4 +
        26099228029948*u*v^3 +
        67401299301722*u^2*v^2 +
        71301902092348*u^3*v +
        26450849347762*u^4) / 625000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (749 / 200) ≤ w) (hr : w ≤ (849 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 749
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 849 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (10000 +
        3442999836*v^2 +
        9542242272*u*v +
        5901612436*u^2) / 200000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (100000000 +
        26450849347762*v^4 +
        243809378585848*u*v^3 +
        767934065450972*u^2*v^2 +
        948711340535448*u^3*v +
        400112104322562*u^4) / 160000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (849 / 200) ≤ w) (hr : w ≤ (1049 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 849
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1049 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (40000 +
        5901612436*v^2 +
        16325190072*u*v +
        9633057636*u^2) / 800000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1600000000 +
        400112104322562*v^4 +
        2903922570799848*u*v^3 +
        7600985765584172*u^2*v^2 +
        8461637420059048*u^3*v +
        3396082920952162*u^4) / 2560000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (1049 / 200) ≤ w) (hr : w ≤ (1249 / 200)) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 1049
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1249 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 19763) (by norm_num)
  · calc
      0 < (40000 +
        9633057636*v^2 +
        22207040472*u*v +
        11783462836*u^2) / 800000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1600000000 +
        3396082920952162*v^4 +
        18707025947558248*u*v^3 +
        38337151348081772*u^2*v^2 +
        34635024921297448*u^3*v +
        11640437399821762*u^4) / 2560000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_19 (w : ℝ) (hl : (1249 / 200) ≤ w) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 1249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 19763) (by norm_num)
  · calc
      0 < (113999959877146767 +
        1272872164859599*u +
        3164429808001*u^2 +
        2262685633*u^3) / 500000 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (49 / 200) ≤ w) :
    Under 0 ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3) ((-1376966) + 561674*w) 19763 ((w - (49 / 200))^2) (w^2) := by
  rcases le_total w ((599 / 200) : ℝ) with l0 | r0
  · rcases le_total w ((399 / 200) : ℝ) with l1 | r1
    · rcases le_total w ((199 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((149 / 200) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((249 / 200) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · rcases le_total w ((349 / 200) : ℝ) with l4 | r4
          · exact checkstrip_3 w r3 l4
          · exact checkstrip_4 w r4 l1
    · rcases le_total w ((449 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((53 / 25) : ℝ) with l3 | r3
        · exact checkstrip_5 w r1 l3
        · exact checkstrip_6 w r3 l2
      · rcases le_total w ((549 / 200) : ℝ) with l3 | r3
        · exact checkstrip_7 w r2 l3
        · rcases le_total w ((287 / 100) : ℝ) with l4 | r4
          · exact checkstrip_8 w r3 l4
          · exact checkstrip_9 w r4 l0
  · rcases le_total w ((181 / 50) : ℝ) with l1 | r1
    · rcases le_total w ((699 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((649 / 200) : ℝ) with l3 | r3
        · exact checkstrip_10 w r0 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((2821 / 800) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · rcases le_total w ((1423 / 400) : ℝ) with l4 | r4
          · exact checkstrip_13 w r3 l4
          · exact checkstrip_14 w r4 l1
    · rcases le_total w ((849 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((749 / 200) : ℝ) with l3 | r3
        · exact checkstrip_15 w r1 l3
        · exact checkstrip_16 w r3 l2
      · rcases le_total w ((1049 / 200) : ℝ) with l3 | r3
        · exact checkstrip_17 w r2 l3
        · rcases le_total w ((1249 / 200) : ℝ) with l4 | r4
          · exact checkstrip_18 w r3 l4
          · exact checkstrip_19 w r4

theorem certifiedRow : TotalProof (7 / 10) (121072 / 4000000) := by
  refine ⟨-100, -457785, 1386816, -457964, -1376966, 561674, 19763, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (7 / 10)) (K := 19763)
    (P := fun w => ((-100) + (-457785)*w + 1386816*w^2 + (-457964)*w^3))
    (B := fun w => ((-1376966) + 561674*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((7 / 10) : ℝ)^2/2 = (49 / 200) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((7 / 10) : ℝ)^2/2 = (49 / 200) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T7_10
end
