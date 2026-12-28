import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T12_25

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        1617669*v +
        856505*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1000099*v^3 +
        3272403*u*v^2 +
        1938269*u^2*v +
        320457*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 2*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        856505*v +
        475923*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        640915*v^3 +
        945847*u*v^2 +
        147567*u^2*v +
        6258*u^3) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (49 / 32)) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 32*w - 48
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 49 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        3807391*v +
        3617100*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        25636863*v^3 +
        43939581*u*v^2 +
        21680365*u^2*v +
        3541270*u^3) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (49 / 32) ≤ w) (hr : w ≤ (99 / 64)) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 64*w - 98
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 99 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        7234201*v +
        7043910*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        28330167*v^3 +
        40764281*u*v^2 +
        18943383*u^2*v +
        6672892*u^3) / 65536 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (99 / 64) ≤ w) (hr : w ≤ (25 / 16)) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 64*w - 99
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 100 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        7043910*v +
        6853619*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        6672892*v^3 +
        21093969*u*v^2 +
        45065453*u^2*v +
        30807999*u^3) / 65536 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (25 / 16) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 16*w - 25
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 26 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        1713404*v +
        1523113*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        481374*v^3 +
        4404031*u*v^2 +
        13210705*u^2*v +
        9451671*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 8*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 14 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        761556*v +
        571265*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1181458*v^3 +
        7330451*u*v^2 +
        14285345*u^2*v +
        8299975*u^3) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        285632*v +
        95341*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1037496*v^3 +
        5766133*u*v^2 +
        10249621*u^2*v +
        5684607*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        25401262075*v^3 +
        386483516401*u*v^2 +
        342687332641*u^2*v +
        45143161675*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        228961*v^2 +
        927846*u*v +
        650345*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1005013*v^4 +
        4101754*u*v^3 +
        6637146*u^2*v^2 +
        5173650*u^3*v +
        1657515*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        650345*v^2 +
        1673534*u*v +
        974649*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1657515*v^4 +
        8086470*u*v^3 +
        15375606*u^2*v^2 +
        13403510*u^3*v +
        4481129*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 5 ≤ w) (hr : w ≤ 6) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        974649*v^2 +
        2225062*u*v +
        1201873*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        4481129*v^4 +
        22445522*u*v^3 +
        42501642*u^2*v^2 +
        35969962*u^3*v +
        11456983*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : 6 ≤ w) (hr : w ≤ 7) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 1*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 7 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (1 +
        1201873*v^2 +
        2582430*u*v +
        1332017*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        11456983*v^4 +
        55685902*u*v^3 +
        101649462*u^2*v^2 +
        82544958*u^3*v +
        25148685*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : 7 ≤ w) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 1*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 24270) (by norm_num)
  · calc
      0 < (667162484556 +
        1534876842816*u +
        598995336464*u^2 +
        63538083360*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  rcases le_total w ((7 / 4) : ℝ) with l0 | r0
  · rcases le_total w ((49 / 32) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((25 / 16) : ℝ) with l2 | r2
      · rcases le_total w ((99 / 64) : ℝ) with l3 | r3
        · exact checkcap_3 w r1 l3
        · exact checkcap_4 w r3 l2
      · rcases le_total w ((13 / 8) : ℝ) with l3 | r3
        · exact checkcap_5 w r2 l3
        · exact checkcap_6 w r3 l0
  · rcases le_total w (4 : ℝ) with l1 | r1
    · rcases le_total w (2 : ℝ) with l2 | r2
      · exact checkcap_7 w r0 l2
      · rcases le_total w (3 : ℝ) with l3 | r3
        · exact checkcap_8 w r2 l3
        · exact checkcap_9 w r3 l1
    · rcases le_total w (6 : ℝ) with l2 | r2
      · rcases le_total w (5 : ℝ) with l3 | r3
        · exact checkcap_10 w r1 l3
        · exact checkcap_11 w r3 l2
      · rcases le_total w (7 : ℝ) with l3 | r3
        · exact checkcap_12 w r2 l3
        · exact checkcap_13 w r3

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (72 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  let u : ℝ := 625*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 72 - 625*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (72 +
        505521874*v +
        478119970*u) / 22500 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (373248 +
        6103515624*v^3 +
        1931555859372*u*v^2 +
        2543746771872*u^2*v +
        679366385628*u^3) / 22781250000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (72 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (72 / 625) ≤ w) (hr : w ≤ (913 / 2500)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 2500*w - 288
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 913 - 2500*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        3824959767*v^2 +
        7174192034*u*v +
        3356816642*u^2) / 976562500 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        347835589442047*v^4 +
        829511674448188*u*v^3 +
        694365905442282*u^2*v^2 +
        239453207808188*u^3*v +
        29726033856422*u^4) / 4768371582031250000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (913 / 2500) ≤ w) (hr : w ≤ (2451 / 5000)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 5000*w - 1826
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2451 - 5000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        13427266571*v^2 +
        25933415642*u*v +
        12513733446*u^2) / 3906250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        475616541702767*v^4 +
        938073587751068*u*v^3 +
        577971453661602*u^2*v^2 +
        163717607756068*u^3*v +
        51165846627142*u^4) / 76293945312500000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (2451 / 5000) ≤ w) (hr : w ≤ (769 / 1250)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 5000*w - 2451
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3076 - 5000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        12513733446*v^2 +
        24121518142*u*v +
        11615369071*u^2) / 3906250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        51165846627142*v^4 +
        245609165261068*u*v^3 +
        823646126176602*u^2*v^2 +
        1046508025891068*u^3*v +
        420267864832767*u^4) / 76293945312500000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (769 / 1250) ≤ w) (hr : w ≤ (697 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 1250*w - 769
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1394 - 1250*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        725960566*v^2 +
        1229226132*u*v +
        510849941*u^2) / 244140625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        1641671347002*v^4 +
        16481739035508*u*v^3 +
        52453266368262*u^2*v^2 +
        47835618205508*u^3*v +
        13185066010127*u^4) / 298023223876953125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (697 / 625) ≤ w) (hr : w ≤ (2019 / 1250)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 1250*w - 1394
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2019 - 1250*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        510849941*v^2 +
        814173632*u*v +
        310908066*u^2) / 244140625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        13185066010127*v^4 +
        57644909875508*u*v^3 +
        81881141378262*u^2*v^2 +
        41226020295508*u^3*v +
        6767369267002*u^4) / 298023223876953125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (2019 / 1250) ≤ w) (hr : w ≤ (4663 / 2500)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 2500*w - 4038
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4663 - 2500*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        1243632267*v^2 +
        2102549534*u*v +
        866501642*u^2) / 976562500 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        108277908272047*v^4 +
        319859287268188*u*v^3 +
        305139596547282*u^2*v^2 +
        102830542503188*u^3*v +
        12234971436422*u^4) / 4768371582031250000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (4663 / 2500) ≤ w) (hr : w ≤ (9951 / 5000)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 5000*w - 9326
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9951 - 5000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        3466006571*v^2 +
        6192920642*u*v +
        2734498446*u^2) / 3906250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        195759542982767*v^4 +
        351912917871068*u*v^3 +
        161412686341602*u^2*v^2 +
        111861119126068*u^3*v +
        109564454157142*u^4) / 76293945312500000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (9951 / 5000) ≤ w) (hr : w ≤ (1322 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 5000*w - 9951
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10576 - 5000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        2734498446*v^2 +
        4745073142*u*v +
        2018159071*u^2) / 3906250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        109564454157142*v^4 +
        764654514131068*u*v^3 +
        2119792871356602*u^2*v^2 +
        2457466931011068*u^3*v +
        995726766112767*u^4) / 76293945312500000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (1322 / 625) ≤ w) (hr : w ≤ (5913 / 2500)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 2500*w - 5288
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5913 - 2500*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        504539767*v^2 +
        654702034*u*v +
        157746642*u^2) / 976562500 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        62232922882047*v^4 +
        439611708208188*u*v^3 +
        1125875756082282*u^2*v^2 +
        1224566829068188*u^3*v +
        479032504796422*u^4) / 4768371582031250000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (5913 / 2500) ≤ w) (hr : w ≤ (24277 / 10000)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 10000*w - 23652
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 24277 - 10000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        2523946287*v^2 +
        3691057574*u*v +
        1174695662*u^2) / 15625000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        122632321227884287*v^4 +
        534789329079057148*u*v^3 +
        873795984632365722*u^2*v^2 +
        633971544282847148*u^3*v +
        172335530148138662*u^4) / 1220703125000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (24277 / 10000) ≤ w) (hr : w ≤ (12451 / 5000)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 10000*w - 24277
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 24902 - 10000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 24270) (by norm_num)
  · calc
      0 < (244140625 +
        7680299815176760592*v^3 +
        39553298507117111151*u*v^2 +
        49411639971614487401*u^2*v +
        17635592700816714967*u^3) / 1525878906250000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (12451 / 5000) ≤ w) (hr : w ≤ (25527 / 10000)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 10000*w - 24902
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 25527 - 10000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 24270) (by norm_num)
  · calc
      0 < (244140625 +
        17635592700816714967*v^3 +
        56401916233285802401*u*v^2 +
        53533851030459741151*u^2*v +
        14864478919133231842*u^3) / 1525878906250000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (25527 / 10000) ≤ w) (hr : w ≤ (3269 / 1250)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 10000*w - 25527
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 26152 - 10000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        45266215716*v^2 +
        250953645182*u*v +
        204739382591*u^2) / 1953125000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        25342787788162713306*v^4 +
        92620292249536205724*u*v^3 +
        126364405706233118586*u^2*v^2 +
        76273544829203785724*u^3*v +
        17187013915154706431*u^4) / 152587890625000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (3269 / 1250) ≤ w) (hr : w ≤ (7163 / 2500)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 2500*w - 6538
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 7163 - 2500*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        12796211411*v^2 +
        65223702822*u*v +
        51479444536*u^2) / 122070312500 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        67136773106073071*v^4 +
        150961324165152284*u*v^3 +
        91679253205893426*u^2*v^2 +
        8006710324997284*u^3*v +
        522338988729946*u^4) / 596046447753906250000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : (7163 / 2500) ≤ w) (hr : w ≤ (29277 / 10000)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 10000*w - 28652
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 29277 - 10000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        823671112591*v^2 +
        1798282970182*u*v +
        973663810716*u^2) / 1953125000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        133718781114866431*v^4 +
        156164444774505724*u*v^3 +
        798871146246818586*u^2*v^2 +
        1705989711535835724*u^3*v +
        929934559759203306*u^4) / 152587890625000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (29277 / 10000) ≤ w) (hr : w ≤ (14951 / 5000)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 10000*w - 29277
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 29902 - 10000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        973663810716*v^2 +
        2096372272682*u*v +
        1121760415091*u^2) / 1953125000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        929934559759203306*v^4 +
        5733486766537790724*u*v^3 +
        12881362311252683586*u^2*v^2 +
        12325349514077245724*u^3*v +
        4247909740413696431*u^4) / 152587890625000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (14951 / 5000) ≤ w) (hr : w ≤ (1947 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 5000*w - 14951
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 15576 - 5000*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        280440103772*v^2 +
        634454486294*u*v +
        353066335647*u^2) / 488281250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        265494358775856026*v^4 +
        1645263616050616604*u*v^3 +
        3691017748372494906*u^2*v^2 +
        3530636221391876604*u^3*v +
        1219758061104689151*u^4) / 9536743164062500000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (1947 / 625) ≤ w) (hr : w ≤ (2572 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 625*w - 1947
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2572 - 625*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        22066645977*v^2 +
        79972384454*u*v +
        54113550977*u^2) / 30517578125 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        595584990773773*v^4 +
        7649511928043842*u*v^3 +
        32426821177770138*u^2*v^2 +
        50261311768878842*u^3*v +
        25629079149472523*u^4) / 4656612873077392578125 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (2572 / 625) ≤ w) (hr : w ≤ (3197 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 625*w - 2572
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3197 - 625*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        54113550977*v^2 +
        136481819454*u*v +
        78576080977*u^2) / 30517578125 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        25629079149472523*v^4 +
        154771321426901342*u*v^3 +
        345956850151837638*u^2*v^2 +
        339052564339611342*u^3*v +
        122978618086296273*u^4) / 4656612873077392578125 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_19 (w : ℝ) (hl : (3197 / 625) ≤ w) (hr : w ≤ (3822 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 625*w - 3197
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3822 - 625*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        78576080977*v^2 +
        177822504454*u*v +
        95454235977*u^2) / 30517578125 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        122978618086296273*v^4 +
        644776380350758842*u*v^3 +
        1263128298185280138*u^2*v^2 +
        1095741085866593842*u^3*v +
        355151211566870023*u^4) / 4656612873077392578125 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_20 (w : ℝ) (hl : (3822 / 625) ≤ w) (hr : w ≤ (4447 / 625)) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 625*w - 3822
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4447 - 625*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 24270) (by norm_num)
  · calc
      0 < (390625 +
        95454235977*v^2 +
        203994439454*u*v +
        104748015977*u^2) / 30517578125 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (152587890625 +
        355151211566870023*v^4 +
        1745468606668366342*u*v^3 +
        3212310860590597638*u^2*v^2 +
        2623682552131076342*u^3*v +
        802429748263068773*u^4) / 4656612873077392578125 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_21 (w : ℝ) (hl : (4447 / 625) ≤ w) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  let u : ℝ := 625*w - 4447
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 24270) (by norm_num)
  · calc
      0 < (36862633127587200156 +
        130891798255834944*u +
        77619262259152*u^2 +
        12707616672*u^3) / 48828125 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (72 / 625) ≤ w) :
    Under 0 ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3) ((-1617670) + 761164*w) 24270 ((w - (72 / 625))^2) (w^2) := by
  rcases le_total w ((12451 / 5000) : ℝ) with l0 | r0
  · rcases le_total w ((2019 / 1250) : ℝ) with l1 | r1
    · rcases le_total w ((2451 / 5000) : ℝ) with l2 | r2
      · rcases le_total w ((913 / 2500) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((769 / 1250) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · rcases le_total w ((697 / 625) : ℝ) with l4 | r4
          · exact checkstrip_3 w r3 l4
          · exact checkstrip_4 w r4 l1
    · rcases le_total w ((1322 / 625) : ℝ) with l2 | r2
      · rcases le_total w ((4663 / 2500) : ℝ) with l3 | r3
        · exact checkstrip_5 w r1 l3
        · rcases le_total w ((9951 / 5000) : ℝ) with l4 | r4
          · exact checkstrip_6 w r3 l4
          · exact checkstrip_7 w r4 l2
      · rcases le_total w ((5913 / 2500) : ℝ) with l3 | r3
        · exact checkstrip_8 w r2 l3
        · rcases le_total w ((24277 / 10000) : ℝ) with l4 | r4
          · exact checkstrip_9 w r3 l4
          · exact checkstrip_10 w r4 l0
  · rcases le_total w ((14951 / 5000) : ℝ) with l1 | r1
    · rcases le_total w ((3269 / 1250) : ℝ) with l2 | r2
      · rcases le_total w ((25527 / 10000) : ℝ) with l3 | r3
        · exact checkstrip_11 w r0 l3
        · exact checkstrip_12 w r3 l2
      · rcases le_total w ((7163 / 2500) : ℝ) with l3 | r3
        · exact checkstrip_13 w r2 l3
        · rcases le_total w ((29277 / 10000) : ℝ) with l4 | r4
          · exact checkstrip_14 w r3 l4
          · exact checkstrip_15 w r4 l1
    · rcases le_total w ((3197 / 625) : ℝ) with l2 | r2
      · rcases le_total w ((1947 / 625) : ℝ) with l3 | r3
        · exact checkstrip_16 w r1 l3
        · rcases le_total w ((2572 / 625) : ℝ) with l4 | r4
          · exact checkstrip_17 w r3 l4
          · exact checkstrip_18 w r4 l2
      · rcases le_total w ((3822 / 625) : ℝ) with l3 | r3
        · exact checkstrip_19 w r2 l3
        · rcases le_total w ((4447 / 625) : ℝ) with l4 | r4
          · exact checkstrip_20 w r3 l4
          · exact checkstrip_21 w r4

theorem certifiedRow : TotalProof (12 / 25) (579516 / 4000000) := by
  refine ⟨-100, -272106, 1606240, -654492, -1617670, 761164, 24270, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (12 / 25)) (K := 24270)
    (P := fun w => ((-100) + (-272106)*w + 1606240*w^2 + (-654492)*w^3))
    (B := fun w => ((-1617670) + 761164*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((12 / 25) : ℝ)^2/2 = (72 / 625) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((12 / 25) : ℝ)^2/2 = (72 / 625) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T12_25
end
