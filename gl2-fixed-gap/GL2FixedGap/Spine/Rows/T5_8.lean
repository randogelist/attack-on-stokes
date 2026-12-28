import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T5_8

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        1610241*v +
        887160*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1000099*v^3 +
        3433610*u*v^2 +
        2253440*u^2*v +
        416047*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 2*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        1774321*v +
        1051240*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1664191*v^3 +
        2981975*u*v^2 +
        1146248*u^2*v +
        126523*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 8*w - 12
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        4204963*v +
        3481882*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        8097535*v^3 +
        12025741*u*v^2 +
        4035069*u^2*v +
        404922*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (53 / 32)) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 32*w - 52
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 53 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        13927531*v +
        13204450*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        25915071*v^3 +
        32620365*u*v^2 +
        8176993*u^2*v +
        1769758*u^3) / 16384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (53 / 32) ≤ w) (hr : w ≤ (27 / 16)) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 32*w - 53
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 54 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        13204450*v +
        12481369*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1769758*v^3 +
        2441555*u*v^2 +
        21149489*u^2*v +
        20775751*u^3) / 16384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (27 / 16) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 16*w - 27
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 28 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        6240684*v +
        5517603*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2596968*v^3 +
        18085345*u*v^2 +
        39614701*u^2*v +
        24424383*u^3) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        1379400*v +
        656319*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        381630*v^3 +
        3248543*u*v^2 +
        8384469*u^2*v +
        5815615*u^3) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (17 / 8)) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 8*w - 16
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 17 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        1312639*v +
        589558*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        46524927*v^3 +
        175824285*u*v^2 +
        219926689*u^2*v +
        90925390*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (9 / 4)) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 8*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 18 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        2086583827979*v^3 +
        8527182762346*u*v^2 +
        10505935906561*u^2*v +
        4073316309683*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        1018329077420*v^3 +
        3911993743504*u*v^2 +
        4504260133021*u^2*v +
        1626554141915*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        406638535478*v^3 +
        1407616752796*u*v^2 +
        1378453802365*u^2*v +
        409392935003*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        77122*v^2 +
        556073*u*v +
        425409*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1011319*v^4 +
        3922410*u*v^3 +
        5999042*u^2*v^2 +
        4470419*u^3*v +
        1409239*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        425409*v^2 +
        1145563*u*v +
        666612*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1409239*v^4 +
        6803493*u*v^3 +
        12998264*u^2*v^2 +
        11524378*u^3*v +
        3947139*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : 5 ≤ w) (hr : w ≤ 6) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (1 +
        666612*v^2 +
        1520885*u*v +
        800731*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        3947139*v^4 +
        20052734*u*v^3 +
        38583332*u^2*v^2 +
        33205475*u^3*v +
        10754509*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_14 (w : ℝ) (hl : 6 ≤ w) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 1*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 26771) (by norm_num)
  · calc
      0 < (510464213016 +
        921727117396*u +
        453400252283*u^2 +
        63834699912*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w ((13 / 8) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((27 / 16) : ℝ) with l2 | r2
      · rcases le_total w ((53 / 32) : ℝ) with l3 | r3
        · exact checkcap_3 w r1 l3
        · exact checkcap_4 w r3 l2
      · rcases le_total w ((7 / 4) : ℝ) with l3 | r3
        · exact checkcap_5 w r2 l3
        · exact checkcap_6 w r3 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · rcases le_total w ((9 / 4) : ℝ) with l2 | r2
      · rcases le_total w ((17 / 8) : ℝ) with l3 | r3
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

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (25 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  let u : ℝ := 128*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 25 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (25 +
        206110975*v +
        188033950*u) / 3200 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (15625 +
        4194303*v^3 +
        3562283005*u*v^2 +
        4530410301*u^2*v +
        1158608474*u^3) / 655360000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (25 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (25 / 128) ≤ w) (hr : w ≤ (89 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 25
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 89 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (4096 +
        188033950*v^2 +
        329790716*u*v +
        143470110*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16777216 +
        28965211874*v^4 +
        48367415240*u*v^3 +
        25003343372*u^2*v^2 +
        4123994184*u^3*v +
        277318434*u^4) / 17592186044416 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (89 / 128) ≤ w) (hr : w ≤ (105 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 89
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 105 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (256 +
        143470110*v^2 +
        276227596*u*v +
        132864570*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        277318434*v^4 +
        355593624*u*v^3 +
        296324732*u^2*v^2 +
        484776120*u^3*v +
        273579954*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (105 / 128) ≤ w) (hr : w ≤ (121 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 105
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 121 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (256 +
        132864570*v^2 +
        255230684*u*v +
        122473198*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        273579954*v^4 +
        1703863512*u*v^3 +
        3953586908*u^2*v^2 +
        3766950392*u^3*v +
        1250500418*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (121 / 128) ≤ w) (hr : w ≤ (153 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 153 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1024 +
        122473198*v^2 +
        224377820*u*v +
        102332958*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        1250500418*v^4 +
        7472104232*u*v^3 +
        15536263148*u^2*v^2 +
        12893901672*u^3*v +
        3688896354*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (153 / 128) ≤ w) (hr : w ≤ (217 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 153
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 217 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (4096 +
        102332958*v^2 +
        165242108*u*v +
        64622494*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16777216 +
        3688896354*v^4 +
        18478952904*u*v^3 +
        29255225612*u^2*v^2 +
        15223597640*u^3*v +
        2512892834*u^4) / 17592186044416 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (217 / 128) ≤ w) (hr : w ≤ (249 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 217
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 249 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1024 +
        64622494*v^2 +
        111246428*u*v +
        47052270*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        2512892834*v^4 +
        7465558184*u*v^3 +
        6984764972*u^2*v^2 +
        2175961320*u^3*v +
        253515714*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (249 / 128) ≤ w) (hr : w ≤ (265 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 265 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (256 +
        47052270*v^2 +
        85533596*u*v +
        38588410*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        253515714*v^4 +
        433113624*u*v^3 +
        272740412*u^2*v^2 +
        383971640*u^3*v +
        297682514*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (265 / 128) ≤ w) (hr : w ≤ (281 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 265
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 281 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (256 +
        38588410*v^2 +
        68820044*u*v +
        30338718*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        297682514*v^4 +
        1997488472*u*v^3 +
        5113290908*u^2*v^2 +
        5576028792*u^3*v +
        2169397218*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (281 / 128) ≤ w) (hr : w ≤ (313 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 281
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 313 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (1024 +
        30338718*v^2 +
        44392220*u*v +
        14481838*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        2169397218*v^4 +
        14880709032*u*v^3 +
        37232095148*u^2*v^2 +
        39928418792*u^3*v +
        15517289474*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (313 / 128) ≤ w) (hr : w ≤ (329 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 313
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 329 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26771) (by norm_num)
  · calc
      0 < (256 +
        14481838*v^2 +
        21249404*u*v +
        6874650*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        15517289474*v^4 +
        73139527448*u*v^3 +
        128952489404*u^2*v^2 +
        100788977208*u^3*v +
        29465579154*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (329 / 128) ≤ w) (hr : w ≤ (345 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 329
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 345 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 26771) (by norm_num)
  · calc
      0 < (4096 +
        32649797609688*v^3 +
        2204958880959160*u*v^2 +
        3478846209349096*u^2*v +
        1339220492354568*u^3) / 1073741824 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (345 / 128) ≤ w) (hr : w ≤ (361 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 345
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 361 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 26771) (by norm_num)
  · calc
      0 < (4096 +
        1339220492354568*v^3 +
        4556476744778312*u*v^2 +
        4360219951817592*u^2*v +
        1175647065748792*u^3) / 1073741824 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (361 / 128) ≤ w) (hr : w ≤ (377 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 361
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 377 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (256 +
        26137468*v^2 +
        483451288*u*v +
        450460444*u^2) / 2097152 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        11267745549938*v^4 +
        37944627409032*u*v^3 +
        47067017628908*u^2*v^2 +
        25462910452232*u^3*v +
        5074529146674*u^4) / 17592186044416 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (377 / 128) ≤ w) (hr : w ≤ (393 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 377
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 393 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (256 +
        450460444*v^2 +
        1318390488*u*v +
        861076668*u^2) / 2097152 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        5074529146674*v^4 +
        15133322721160*u*v^3 +
        16078254435692*u^2*v^2 +
        7153450373384*u^3*v +
        1135743976434*u^4) / 17592186044416 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : (393 / 128) ≤ w) (hr : w ≤ (401 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 393
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 401 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (64 +
        861076668*v^2 +
        1924034760*u*v +
        1061244748*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        1135743976434*v^4 +
        3237738671912*u*v^3 +
        3256843950668*u^2*v^2 +
        1356674158312*u^3*v +
        201934557138*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (401 / 128) ≤ w) (hr : w ≤ (405 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 401
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 405 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (16 +
        1061244748*v^2 +
        2221716864*u*v +
        1160043780*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        201934557138*v^4 +
        533270263672*u*v^3 +
        487810652828*u^2*v^2 +
        185256866072*u^3*v +
        28788773154*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (405 / 128) ≤ w) (hr : w ≤ (409 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 405
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 409 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (16 +
        1160043780*v^2 +
        2418458256*u*v +
        1257986140*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        28788773154*v^4 +
        45053319160*u*v^3 +
        67200012092*u^2*v^2 +
        116130695704*u^3*v +
        65202082994*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (409 / 128) ≤ w) (hr : w ≤ (537 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 409
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 537 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (16384 +
        1257986140*v^2 +
        5636421048*u*v +
        3939818844*u^2) / 134217728 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        65202082994*v^4 +
        4890492692680*u*v^3 +
        126941178674732*u^2*v^2 +
        297240029533384*u^3*v +
        182310427060914*u^4) / 72057594037927936 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (537 / 128) ≤ w) (hr : w ≤ (665 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 537
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 665 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (16384 +
        3939818844*v^2 +
        10122854328*u*v +
        5744419420*u^2) / 134217728 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        182310427060914*v^4 +
        1161243386953928*u*v^3 +
        2718951250936364*u^2*v^2 +
        2769927533554888*u^3*v +
        1037095528104114*u^4) / 72057594037927936 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_19 (w : ℝ) (hl : (665 / 128) ≤ w) (hr : w ≤ (793 / 128)) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 665
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 793 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26771) (by norm_num)
  · calc
      0 < (16384 +
        5744419420*v^2 +
        12854823352*u*v +
        6671787868*u^2) / 134217728 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        1037095528104114*v^4 +
        5526836691278024*u*v^3 +
        10989678724105772*u^2*v^2 +
        9662488113464520*u^3*v +
        3169736838125234*u^4) / 72057594037927936 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_20 (w : ℝ) (hl : (793 / 128) ≤ w) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 793
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 26771) (by norm_num)
  · calc
      0 < (157594810642637129 +
        2265378596045283*u +
        7852854348203*u^2 +
        7979337489*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (25 / 128) ≤ w) :
    Under 0 ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3) ((-1610242) + 723081*w) 26771 ((w - (25 / 128))^2) (w^2) := by
  rcases le_total w ((329 / 128) : ℝ) with l0 | r0
  · rcases le_total w ((217 / 128) : ℝ) with l1 | r1
    · rcases le_total w ((105 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((89 / 128) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((121 / 128) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · rcases le_total w ((153 / 128) : ℝ) with l4 | r4
          · exact checkstrip_3 w r3 l4
          · exact checkstrip_4 w r4 l1
    · rcases le_total w ((265 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((249 / 128) : ℝ) with l3 | r3
        · exact checkstrip_5 w r1 l3
        · exact checkstrip_6 w r3 l2
      · rcases le_total w ((281 / 128) : ℝ) with l3 | r3
        · exact checkstrip_7 w r2 l3
        · rcases le_total w ((313 / 128) : ℝ) with l4 | r4
          · exact checkstrip_8 w r3 l4
          · exact checkstrip_9 w r4 l0
  · rcases le_total w ((401 / 128) : ℝ) with l1 | r1
    · rcases le_total w ((361 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((345 / 128) : ℝ) with l3 | r3
        · exact checkstrip_10 w r0 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((377 / 128) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · rcases le_total w ((393 / 128) : ℝ) with l4 | r4
          · exact checkstrip_13 w r3 l4
          · exact checkstrip_14 w r4 l1
    · rcases le_total w ((537 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((405 / 128) : ℝ) with l3 | r3
        · exact checkstrip_15 w r1 l3
        · rcases le_total w ((409 / 128) : ℝ) with l4 | r4
          · exact checkstrip_16 w r3 l4
          · exact checkstrip_17 w r4 l2
      · rcases le_total w ((665 / 128) : ℝ) with l3 | r3
        · exact checkstrip_18 w r2 l3
        · rcases le_total w ((793 / 128) : ℝ) with l4 | r4
          · exact checkstrip_19 w r3 l4
          · exact checkstrip_20 w r4

theorem certifiedRow : TotalProof (5 / 8) (305292 / 4000000) := by
  refine ⟨-100, -433313, 1613483, -596118, -1610242, 723081, 26771, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (5 / 8)) (K := 26771)
    (P := fun w => ((-100) + (-433313)*w + 1613483*w^2 + (-596118)*w^3))
    (B := fun w => ((-1610242) + 723081*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((5 / 8) : ℝ)^2/2 = (25 / 128) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((5 / 8) : ℝ)^2/2 = (25 / 128) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T5_8
end
