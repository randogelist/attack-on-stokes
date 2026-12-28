import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T3_4

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        689500*v +
        485836*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1000099*v^3 +
        3274258*u*v^2 +
        2851823*u^2*v +
        748390*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        485836*v +
        282172*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        748390*v^3 +
        1638517*u*v^2 +
        847646*u^2*v +
        128245*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 2*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        282172*v +
        180340*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        512983*v^3 +
        613127*u*v^2 +
        15265*u^2*v +
        484*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ (81 / 32)) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 32*w - 80
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 81 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        360681*v +
        347952*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1986559*v^3 +
        2423549*u*v^2 +
        8232205*u^2*v +
        7880578*u^3) / 16384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (81 / 32) ≤ w) (hr : w ≤ (41 / 16)) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 32*w - 81
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 82 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        347952*v +
        335223*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        7880578*v^3 +
        39051263*u*v^2 +
        64061665*u^2*v +
        32976343*u^3) / 16384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (41 / 16) ≤ w) (hr : w ≤ (21 / 8)) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 16*w - 41
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 42 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        167611*v +
        154882*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        4122042*v^3 +
        21082967*u*v^2 +
        34728289*u^2*v +
        17852727*u^3) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (21 / 8) ≤ w) (hr : w ≤ (11 / 4)) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 8*w - 21
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 22 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        154882*v +
        129424*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2231590*v^3 +
        11402243*u*v^2 +
        18702001*u^2*v +
        9616711*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (11 / 4) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 4*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        129424*v +
        78508*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1202088*v^3 +
        6143297*u*v^2 +
        10104517*u^2*v +
        5248671*u^3) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ (13 / 4)) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 4*w - 12
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        78508*v +
        27592*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        5248671*v^3 +
        21387509*u*v^2 +
        28709281*u^2*v +
        12655806*u^3) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (13 / 4) ≤ w) (hr : w ≤ (7 / 2)) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 4*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 14 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        13297202698*v^3 +
        56352587273*u*v^2 +
        69896171755*u^2*v +
        26940747253*u^3) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (7 / 2) ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 2*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        13470373626*v^3 +
        51337190882*u*v^2 +
        57028231930*u^2*v +
        19561254966*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        19561254966*v^3 +
        61994830834*u*v^2 +
        49163864450*u^2*v +
        9929010918*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : 5 ≤ w) (hr : w ≤ 6) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        94618*v^2 +
        299220*u*v +
        195234*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1007779*v^4 +
        4107777*u*v^3 +
        6478292*u^2*v^2 +
        4725111*u^3*v +
        1351501*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : 6 ≤ w) (hr : w ≤ 7) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 1*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 7 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        195234*v^2 +
        481716*u*v +
        277114*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1351501*v^4 +
        6086897*u*v^3 +
        10563650*u^2*v^2 +
        8352091*u^3*v +
        2528521*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_14 (w : ℝ) (hl : 7 ≤ w) (hr : w ≤ 8) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 1*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        277114*v^2 +
        626740*u*v +
        340258*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2528521*v^4 +
        11876077*u*v^3 +
        21135608*u^2*v^2 +
        16855283*u^3*v +
        5071915*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_15 (w : ℝ) (hl : 8 ≤ w) (hr : w ≤ 9) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 1*w - 8
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        340258*v^2 +
        734292*u*v +
        384666*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        5071915*v^4 +
        23720037*u*v^3 +
        41729870*u^2*v^2 +
        32704239*u^3*v +
        9627175*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_16 (w : ℝ) (hl : 9 ≤ w) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 1*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 4684) (by norm_num)
  · calc
      0 < (32406068647 +
        81794917936*u +
        31838802720*u^2 +
        3198722336*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  rcases le_total w (3 : ℝ) with l0 | r0
  · rcases le_total w ((81 / 32) : ℝ) with l1 | r1
    · rcases le_total w (2 : ℝ) with l2 | r2
      · rcases le_total w (1 : ℝ) with l3 | r3
        · exact checkcap_0 w hl l3
        · exact checkcap_1 w r3 l2
      · rcases le_total w ((5 / 2) : ℝ) with l3 | r3
        · exact checkcap_2 w r2 l3
        · exact checkcap_3 w r3 l1
    · rcases le_total w ((21 / 8) : ℝ) with l2 | r2
      · rcases le_total w ((41 / 16) : ℝ) with l3 | r3
        · exact checkcap_4 w r1 l3
        · exact checkcap_5 w r3 l2
      · rcases le_total w ((11 / 4) : ℝ) with l3 | r3
        · exact checkcap_6 w r2 l3
        · exact checkcap_7 w r3 l0
  · rcases le_total w (5 : ℝ) with l1 | r1
    · rcases le_total w ((7 / 2) : ℝ) with l2 | r2
      · rcases le_total w ((13 / 4) : ℝ) with l3 | r3
        · exact checkcap_8 w r0 l3
        · exact checkcap_9 w r3 l2
      · rcases le_total w (4 : ℝ) with l3 | r3
        · exact checkcap_10 w r2 l3
        · exact checkcap_11 w r3 l1
    · rcases le_total w (7 : ℝ) with l2 | r2
      · rcases le_total w (6 : ℝ) with l3 | r3
        · exact checkcap_12 w r1 l3
        · exact checkcap_13 w r3 l2
      · rcases le_total w (8 : ℝ) with l3 | r3
        · exact checkcap_14 w r2 l3
        · rcases le_total w (9 : ℝ) with l4 | r4
          · exact checkcap_15 w r3 l4
          · exact checkcap_16 w r4

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (9 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  let u : ℝ := 32*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (9 +
        1379001*v +
        1264440*u) / 18 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (729 +
        1638399*v^3 +
        1267327485*u*v^2 +
        1627210557*u^2*v +
        423751098*u^3) / 11943936 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (9 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (9 / 32) ≤ w) (hr : w ≤ (25 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 25 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (256 +
        1264440*v^2 +
        2325216*u*v +
        1065460*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        423751098*v^4 +
        1062191480*u*v^3 +
        971234060*u^2*v^2 +
        383441048*u^3*v +
        55443786*u^4) / 1073741824 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (25 / 32) ≤ w) (hr : w ≤ (33 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 25
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (64 +
        1065460*v^2 +
        2033772*u*v +
        969483*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        55443786*v^4 +
        140942192*u*v^3 +
        128557268*u^2*v^2 +
        50029184*u^3*v +
        7270098*u^4) / 67108864 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (33 / 32) ≤ w) (hr : w ≤ (41 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 41 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (64 +
        969483*v^2 +
        1844160*u*v +
        875848*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        7270098*v^4 +
        8131600*u*v^3 +
        2864516*u^2*v^2 +
        5579808*u^3*v +
        3876570*u^4) / 67108864 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (41 / 32) ≤ w) (hr : w ≤ (73 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 41
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 73 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (1024 +
        875848*v^2 +
        1381840*u*v +
        524728*u^2) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        3876570*v^4 +
        55212168*u*v^3 +
        292529276*u^2*v^2 +
        202242760*u^3*v +
        37791738*u^4) / 17179869184 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (73 / 32) ≤ w) (hr : w ≤ (89 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 73
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 89 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (256 +
        524728*v^2 +
        883264*u*v +
        363220*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        37791738*v^4 +
        125629048*u*v^3 +
        128274572*u^2*v^2 +
        40114584*u^3*v +
        4473738*u^4) / 1073741824 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (89 / 32) ≤ w) (hr : w ≤ (97 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 89
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 97 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (64 +
        363220*v^2 +
        648028*u*v +
        285979*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        4473738*v^4 +
        6785136*u*v^3 +
        2206292*u^2*v^2 +
        5511040*u^3*v +
        5915922*u^4) / 67108864 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (97 / 32) ≤ w) (hr : w ≤ (105 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 97
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 105 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (64 +
        285979*v^2 +
        495888*u*v +
        211080*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        5915922*v^4 +
        41816336*u*v^3 +
        111122180*u^2*v^2 +
        125217056*u^3*v +
        50295066*u^4) / 67108864 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (105 / 32) ≤ w) (hr : w ≤ (121 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 105
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 121 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (256 +
        211080*v^2 +
        274704*u*v +
        68308*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        50295066*v^4 +
        353106680*u*v^3 +
        906515276*u^2*v^2 +
        1002547736*u^3*v +
        403640490*u^4) / 1073741824 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (121 / 32) ≤ w) (hr : w ≤ (129 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 129 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 4684) (by norm_num)
  · calc
      0 < (64 +
        68308*v^2 +
        67572*u*v +
        435*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        403640490*v^4 +
        1920569072*u*v^3 +
        3420043028*u^2*v^2 +
        2701296128*u^3*v +
        798481458*u^4) / 67108864 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (129 / 32) ≤ w) (hr : w ≤ (137 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 129
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 137 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 4684) (by norm_num)
  · calc
      0 < (512 +
        934973123912*v^3 +
        3396678775984*u*v^2 +
        2974540445768*u^2*v +
        564014351072*u^3) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (137 / 32) ≤ w) (hr : w ≤ (153 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 137
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 153 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (256 +
        1373244*v^2 +
        10647320*u*v +
        8974300*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        9316850082*v^4 +
        20751294024*u*v^3 +
        11935048460*u^2*v^2 +
        432738760*u^3*v +
        8876898*u^4) / 17179869184 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (153 / 32) ≤ w) (hr : w ≤ (77 / 16)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 153
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 154 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        8974300*v^2 +
        18404930*u*v +
        9429459*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        8876898*v^4 +
        10680644*u*v^3 +
        20538722*u^2*v^2 +
        44996252*u^3*v +
        26262447*u^4) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (77 / 16) ≤ w) (hr : w ≤ (155 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 154
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 155 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1 +
        9429459*v^2 +
        19312906*u*v +
        9882276*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        26262447*v^4 +
        165103324*u*v^3 +
        380859938*u^2*v^2 +
        371917524*u^3*v +
        129899634*u^4) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (155 / 32) ≤ w) (hr : w ≤ (157 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 155
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 157 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (4 +
        9882276*v^2 +
        20667844*u*v +
        10780884*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16 +
        129899634*v^4 +
        814960560*u*v^3 +
        1843504556*u^2*v^2 +
        1765426096*u^3*v +
        607001202*u^4) / 4194304 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : (157 / 32) ≤ w) (hr : w ≤ (161 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 157
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 161 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (16 +
        10780884*v^2 +
        23349616*u*v +
        12549996*u^2) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        607001202*v^4 +
        3753162232*u*v^3 +
        8374413404*u^2*v^2 +
        7947545496*u^3*v +
        2719592898*u^4) / 67108864 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (161 / 32) ≤ w) (hr : w ≤ (169 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 161
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 169 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (64 +
        12549996*v^2 +
        28600744*u*v +
        15975804*u^2) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        2719592898*v^4 +
        16740023784*u*v^3 +
        37299851180*u^2*v^2 +
        35509200040*u^3*v +
        12234576162*u^4) / 1073741824 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (169 / 32) ≤ w) (hr : w ≤ (201 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 169
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 201 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1024 +
        15975804*v^2 +
        45355064*u*v +
        28180156*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        12234576162*v^4 +
        102654723080*u*v^3 +
        301432040780*u^2*v^2 +
        361142735624*u^3*v +
        151358724258*u^4) / 274877906944 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (201 / 32) ≤ w) (hr : w ≤ (233 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 201
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 233 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1024 +
        28180156*v^2 +
        67365560*u*v +
        37986300*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        151358724258*v^4 +
        849727058440*u*v^3 +
        1767185009228*u^2*v^2 +
        1612839788808*u^3*v +
        545250996258*u^4) / 274877906944 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (233 / 32) ≤ w) (hr : w ≤ (265 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 233
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 265 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1024 +
        37986300*v^2 +
        84579640*u*v +
        45394236*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        545250996258*v^4 +
        2749168181256*u*v^3 +
        5176170186572*u^2*v^2 +
        4312967393032*u^3*v +
        1341942273954*u^4) / 274877906944 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_19 (w : ℝ) (hl : (265 / 32) ≤ w) (hr : w ≤ (297 / 32)) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 265
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 297 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 4684) (by norm_num)
  · calc
      0 < (1024 +
        45394236*v^2 +
        96997304*u*v +
        50403964*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        1341942273954*v^4 +
        6422570798600*u*v^3 +
        11504980403276*u^2*v^2 +
        9142056615176*u^3*v +
        2718932619042*u^4) / 274877906944 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_20 (w : ℝ) (hl : (297 / 32) ≤ w) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 297
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 4684) (by norm_num)
  · calc
      0 < (40206900573633 +
        3214826120651*u +
        34537724691*u^2 +
        99960073*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (9 / 32) ≤ w) :
    Under 0 ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3) ((-689501) + 203664*w) 4684 ((w - (9 / 32))^2) (w^2) := by
  rcases le_total w ((137 / 32) : ℝ) with l0 | r0
  · rcases le_total w ((89 / 32) : ℝ) with l1 | r1
    · rcases le_total w ((33 / 32) : ℝ) with l2 | r2
      · rcases le_total w ((25 / 32) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((41 / 32) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · rcases le_total w ((73 / 32) : ℝ) with l4 | r4
          · exact checkstrip_3 w r3 l4
          · exact checkstrip_4 w r4 l1
    · rcases le_total w ((105 / 32) : ℝ) with l2 | r2
      · rcases le_total w ((97 / 32) : ℝ) with l3 | r3
        · exact checkstrip_5 w r1 l3
        · exact checkstrip_6 w r3 l2
      · rcases le_total w ((121 / 32) : ℝ) with l3 | r3
        · exact checkstrip_7 w r2 l3
        · rcases le_total w ((129 / 32) : ℝ) with l4 | r4
          · exact checkstrip_8 w r3 l4
          · exact checkstrip_9 w r4 l0
  · rcases le_total w ((161 / 32) : ℝ) with l1 | r1
    · rcases le_total w ((77 / 16) : ℝ) with l2 | r2
      · rcases le_total w ((153 / 32) : ℝ) with l3 | r3
        · exact checkstrip_10 w r0 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((155 / 32) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · rcases le_total w ((157 / 32) : ℝ) with l4 | r4
          · exact checkstrip_13 w r3 l4
          · exact checkstrip_14 w r4 l1
    · rcases le_total w ((233 / 32) : ℝ) with l2 | r2
      · rcases le_total w ((169 / 32) : ℝ) with l3 | r3
        · exact checkstrip_15 w r1 l3
        · rcases le_total w ((201 / 32) : ℝ) with l4 | r4
          · exact checkstrip_16 w r3 l4
          · exact checkstrip_17 w r4 l2
      · rcases le_total w ((265 / 32) : ℝ) with l3 | r3
        · exact checkstrip_18 w r2 l3
        · rcases le_total w ((297 / 32) : ℝ) with l4 | r4
          · exact checkstrip_19 w r3 l4
          · exact checkstrip_20 w r4

theorem certifiedRow : TotalProof (3 / 4) (510 / 4000000) := by
  refine ⟨-100, -273961, 696396, -170726, -689501, 203664, 4684, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (3 / 4)) (K := 4684)
    (P := fun w => ((-100) + (-273961)*w + 696396*w^2 + (-170726)*w^3))
    (B := fun w => ((-689501) + 203664*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((3 / 4) : ℝ)^2/2 = (9 / 32) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((3 / 4) : ℝ)^2/2 = (9 / 32) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T3_4
end
