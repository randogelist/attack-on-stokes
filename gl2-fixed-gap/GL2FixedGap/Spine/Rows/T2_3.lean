import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T2_3

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        1523163*v +
        865757*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1000099*v^3 +
        3461324*u*v^2 +
        2391844*u^2*v +
        468132*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 2*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        865757*v +
        537054*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        3745063*v^3 +
        7285397*u*v^2 +
        3499669*u^2*v +
        496848*u^3) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 8*w - 12
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        2148219*v +
        1819516*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        31798335*v^3 +
        63249005*u*v^2 +
        38209417*u^2*v +
        7296260*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (27 / 16)) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 16*w - 26
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 27 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        3639033*v +
        3310330*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        58370087*v^3 +
        109827713*u*v^2 +
        61983067*u^2*v +
        11062954*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (27 / 16) ≤ w) (hr : w ≤ (55 / 32)) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 32*w - 54
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 55 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        6620661*v +
        6291958*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        88503639*v^3 +
        150334097*u*v^2 +
        73258159*u^2*v +
        11965214*u^3) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (55 / 32) ≤ w) (hr : w ≤ (111 / 64)) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 64*w - 110
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 111 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        12583917*v +
        12255214*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        95721719*v^3 +
        137715089*u*v^2 +
        67691863*u^2*v +
        26236006*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (111 / 64) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 64*w - 111
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 112 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        12255214*v +
        11926511*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        26236006*v^3 +
        89724173*u*v^2 +
        181779709*u^2*v +
        118829055*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        745406*v +
        416703*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        29010*v^3 +
        769481*u*v^2 +
        6617677*u^2*v +
        6414719*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (9 / 4)) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 4*w - 8
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        416703*v +
        88000*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        6414719*v^3 +
        31870637*u*v^2 +
        51275401*u^2*v +
        26356996*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        606361840452*v^3 +
        2722620152227*u*v^2 +
        3396870625225*u^2*v +
        1293609915303*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        161701239412*v^3 +
        606093498407*u*v^2 +
        631937602421*u^2*v +
        200542945279*u^3) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        100271472639*v^3 +
        270505651333*u*v^2 +
        127891143553*u^2*v +
        9647372271*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (1 +
        332667*v^2 +
        935844*u*v +
        554815*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1243903*v^4 +
        5813367*u*v^3 +
        10852000*u^2*v^2 +
        9506514*u^3*v +
        3248159*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : 5 ≤ w) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 24181) (by norm_num)
  · calc
      0 < (6354233984 +
        144353157576*u +
        199636703276*u^2 +
        51990407412*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  rcases le_total w ((7 / 4) : ℝ) with l0 | r0
  · rcases le_total w ((13 / 8) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((55 / 32) : ℝ) with l2 | r2
      · rcases le_total w ((27 / 16) : ℝ) with l3 | r3
        · exact checkcap_3 w r1 l3
        · exact checkcap_4 w r3 l2
      · rcases le_total w ((111 / 64) : ℝ) with l3 | r3
        · exact checkcap_5 w r2 l3
        · exact checkcap_6 w r3 l0
  · rcases le_total w ((5 / 2) : ℝ) with l1 | r1
    · rcases le_total w (2 : ℝ) with l2 | r2
      · exact checkcap_7 w r0 l2
      · rcases le_total w ((9 / 4) : ℝ) with l3 | r3
        · exact checkcap_8 w r2 l3
        · exact checkcap_9 w r3 l1
    · rcases le_total w (4 : ℝ) with l2 | r2
      · rcases le_total w (3 : ℝ) with l3 | r3
        · exact checkcap_10 w r1 l3
        · exact checkcap_11 w r3 l2
      · rcases le_total w (5 : ℝ) with l3 | r3
        · exact checkcap_12 w r2 l3
        · exact checkcap_13 w r3

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (2 / 9)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  let u : ℝ := 9*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 9*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (2 +
        6854237*v +
        6196831*u) / 9 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (8 +
        12149*v^3 +
        12484176*u*v^2 +
        15748863*u^2*v +
        3993520*u^3) / 972 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (2 / 9)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (2 / 9) ≤ w) (hr : w ≤ (13 / 18)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 18*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 18*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        24787327*v^2 +
        43658000*u*v +
        19088302*u^2) / 1458 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        127792671*v^4 +
        239852868*u*v^3 +
        151973910*u^2*v^2 +
        37291902*u^3*v +
        3254172*u^4) / 25509168 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (13 / 18) ≤ w) (hr : w ≤ (61 / 72)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 72*w - 52
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 61 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        305412847*v^2 +
        588900110*u*v +
        283704892*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        833068287*v^4 +
        1778659452*u*v^3 +
        1291540410*u^2*v^2 +
        440319348*u^3*v +
        100246086*u^4) / 6530347008 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (61 / 72) ≤ w) (hr : w ≤ (35 / 36)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 72*w - 61
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 70 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        283704892*v^2 +
        545919458*u*v +
        262432195*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        100246086*v^4 +
        361649340*u*v^3 +
        1055530386*u^2*v^2 +
        1311544764*u^3*v +
        523293615*u^4) / 6530347008 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (35 / 36) ≤ w) (hr : w ≤ (11 / 9)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 36*w - 35
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 44 - 36*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        65608048*v^2 +
        120688562*u*v +
        55298143*u^2) / 5832 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        32705850*v^4 +
        228527112*u*v^3 +
        554510682*u^2*v^2 +
        508239228*u^3*v +
        155425791*u^4) / 408146688 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (11 / 9) ≤ w) (hr : w ≤ (31 / 18)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 18*w - 22
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 31 - 18*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        13824535*v^2 +
        22602932*u*v +
        8996026*u^2) / 1458 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        9714111*v^4 +
        53039436*u*v^3 +
        91420578*u^2*v^2 +
        51319158*u^3*v +
        9099888*u^4) / 25509168 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (31 / 18) ≤ w) (hr : w ≤ (71 / 36)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 36*w - 62
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 71 - 36*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        35984107*v^2 +
        62746454*u*v +
        26979976*u^2) / 5832 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        145598223*v^4 +
        463036044*u*v^3 +
        483768522*u^2*v^2 +
        185309400*u^3*v +
        24854682*u^4) / 408146688 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (71 / 36) ≤ w) (hr : w ≤ (151 / 72)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 72*w - 142
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 151 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        107919907*v^2 +
        198266810*u*v +
        90564532*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        397674927*v^4 +
        903574332*u*v^3 +
        632547090*u^2*v^2 +
        241053948*u^3*v +
        120282246*u^4) / 6530347008 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (151 / 72) ≤ w) (hr : w ≤ (20 / 9)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 72*w - 151
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 160 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        90564532*v^2 +
        163991318*u*v +
        73644415*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        120282246*v^4 +
        721204020*u*v^3 +
        2072997306*u^2*v^2 +
        2582998524*u^3*v +
        1116798975*u^4) / 6530347008 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (20 / 9) ≤ w) (hr : w ≤ (49 / 18)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 18*w - 40
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 49 - 18*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        4602775*v^2 +
        5029928*u*v +
        644782*u^2) / 1458 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        4362495*v^4 +
        46890564*u*v^3 +
        178546446*u^2*v^2 +
        269618910*u^3*v +
        139476516*u^4) / 25509168 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (49 / 18) ≤ w) (hr : w ≤ (107 / 36)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 36*w - 98
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 107 - 36*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 24181) (by norm_num)
  · calc
      0 < (729 +
        8501785225239*v^3 +
        68388176469609*u*v^2 +
        73452644651943*u^2*v +
        16724670657852*u^3) / 2834352 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (107 / 36) ≤ w) (hr : w ≤ (29 / 9)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 36*w - 107
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 116 - 36*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        2305414*v^2 +
        64537994*u*v +
        60273919*u^2) / 52488 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        74917471128*v^4 +
        207127046976*u*v^3 +
        193429569978*u^2*v^2 +
        69546173820*u^3*v +
        8484831231*u^4) / 11019960576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (29 / 9) ≤ w) (hr : w ≤ (473 / 144)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 144*w - 464
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 473 - 144*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        964382719*v^2 +
        2152804814*u*v +
        1186463434*u^2) / 839808 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        2172116795391*v^4 +
        6409628852220*u*v^3 +
        6767386358778*u^2*v^2 +
        3014484928236*u^3*v +
        484769277828*u^4) / 2821109907456 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (473 / 144) ≤ w) (hr : w ≤ (955 / 288)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 288*w - 946
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 955 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        4745853739*v^2 +
        9931951586*u*v +
        5184139186*u^2) / 3359232 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        7756308445263*v^4 +
        22421971245660*u*v^3 +
        23258252029554*u^2*v^2 +
        10317356487060*u^3*v +
        1724925909444*u^4) / 45137758519296 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (955 / 288) ≤ w) (hr : w ≤ (241 / 72)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 288*w - 955
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 964 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        5184139186*v^2 +
        10804605158*u*v +
        5618507311*u^2) / 3359232 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        1724925909444*v^4 +
        3482050788492*u*v^3 +
        2752334933850*u^2*v^2 +
        2000388130044*u^3*v +
        1005336726783*u^4) / 45137758519296 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : (241 / 72) ≤ w) (hr : w ≤ (125 / 36)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 72*w - 241
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 250 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        351156706*v^2 +
        810415778*u*v +
        457300411*u^2) / 209952 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        3927096588*v^4 +
        47285867244*u*v^3 +
        292244453730*u^2*v^2 +
        469040091132*u^3*v +
        220313059599*u^4) / 176319369216 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (125 / 36) ≤ w) (hr : w ≤ (67 / 18)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 36*w - 125
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 134 - 36*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        114325102*v^2 +
        280742726*u*v +
        164458963*u^2) / 52488 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        13769566224*v^4 +
        106604783304*u*v^3 +
        288947587050*u^2*v^2 +
        318826591692*u^3*v +
        122872873263*u^4) / 11019960576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (67 / 18) ≤ w) (hr : w ≤ (38 / 9)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 18*w - 67
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 76 - 18*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        41114740*v^2 +
        106317080*u*v +
        63243679*u^2) / 13122 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        7679554578*v^4 +
        52301330982*u*v^3 +
        128252928366*u^2*v^2 +
        133471136484*u^3*v +
        49998636063*u^4) / 688747536 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (38 / 9) ≤ w) (hr : w ≤ (47 / 9)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 9*w - 38
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 47 - 9*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        31621839*v^2 +
        83413956*u*v +
        47874795*u^2) / 6561 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        3124914753*v^4 +
        20815084983*u*v^3 +
        50653600254*u^2*v^2 +
        53254434846*u^3*v +
        20449656363*u^4) / 43046721 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (47 / 9) ≤ w) (hr : w ≤ (56 / 9)) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 9*w - 47
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 56 - 9*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24181) (by norm_num)
  · calc
      0 < (81 +
        47874795*v^2 +
        108085224*u*v +
        56293107*u^2) / 6561 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        20449656363*v^4 +
        110342816058*u*v^3 +
        221918743890*u^2*v^2 +
        197135101497*u^3*v +
        65268168843*u^4) / 43046721 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_19 (w : ℝ) (hl : (56 / 9) ≤ w) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  let u : ℝ := 9*w - 56
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 24181) (by norm_num)
  · calc
      0 < (116447568702496 +
        23364396967620*u +
        1170804591360*u^2 +
        17330135804*u^3) / 243 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (2 / 9) ≤ w) :
    Under 0 ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3) ((-1523164) + 657406*w) 24181 ((w - (2 / 9))^2) (w^2) := by
  rcases le_total w ((107 / 36) : ℝ) with l0 | r0
  · rcases le_total w ((31 / 18) : ℝ) with l1 | r1
    · rcases le_total w ((61 / 72) : ℝ) with l2 | r2
      · rcases le_total w ((13 / 18) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((35 / 36) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · rcases le_total w ((11 / 9) : ℝ) with l4 | r4
          · exact checkstrip_3 w r3 l4
          · exact checkstrip_4 w r4 l1
    · rcases le_total w ((151 / 72) : ℝ) with l2 | r2
      · rcases le_total w ((71 / 36) : ℝ) with l3 | r3
        · exact checkstrip_5 w r1 l3
        · exact checkstrip_6 w r3 l2
      · rcases le_total w ((20 / 9) : ℝ) with l3 | r3
        · exact checkstrip_7 w r2 l3
        · rcases le_total w ((49 / 18) : ℝ) with l4 | r4
          · exact checkstrip_8 w r3 l4
          · exact checkstrip_9 w r4 l0
  · rcases le_total w ((125 / 36) : ℝ) with l1 | r1
    · rcases le_total w ((473 / 144) : ℝ) with l2 | r2
      · rcases le_total w ((29 / 9) : ℝ) with l3 | r3
        · exact checkstrip_10 w r0 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((955 / 288) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · rcases le_total w ((241 / 72) : ℝ) with l4 | r4
          · exact checkstrip_13 w r3 l4
          · exact checkstrip_14 w r4 l1
    · rcases le_total w ((38 / 9) : ℝ) with l2 | r2
      · rcases le_total w ((67 / 18) : ℝ) with l3 | r3
        · exact checkstrip_15 w r1 l3
        · exact checkstrip_16 w r3 l2
      · rcases le_total w ((47 / 9) : ℝ) with l3 | r3
        · exact checkstrip_17 w r2 l3
        · rcases le_total w ((56 / 9) : ℝ) with l4 | r4
          · exact checkstrip_18 w r3 l4
          · exact checkstrip_19 w r4

theorem certifiedRow : TotalProof (2 / 3) (205587 / 4000000) := by
  refine ⟨-100, -461027, 1530507, -537513, -1523164, 657406, 24181, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (2 / 3)) (K := 24181)
    (P := fun w => ((-100) + (-461027)*w + 1530507*w^2 + (-537513)*w^3))
    (B := fun w => ((-1523164) + 657406*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((2 / 3) : ℝ)^2/2 = (2 / 9) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((2 / 3) : ℝ)^2/2 = (2 / 9) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T2_3
end
