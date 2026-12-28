import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T1_2

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        1628407*v +
        863905*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1000099*v^3 +
        3294930*u*v^2 +
        1970807*u^2*v +
        329173*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 2*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        863905*v +
        481654*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2633391*v^3 +
        3967021*u*v^2 +
        715539*u^2*v +
        35106*u^3) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (49 / 32)) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 32*w - 48
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 49 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        7706479*v +
        7324228*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        143798271*v^3 +
        275178237*u*v^2 +
        161221837*u^2*v +
        30495068*u^3) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (49 / 32) ≤ w) (hr : w ≤ (99 / 64)) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 64*w - 98
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 99 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        14648457*v +
        14266206*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        243960551*v^3 +
        452935121*u*v^2 +
        262428123*u^2*v +
        54106750*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (99 / 64) ≤ w) (hr : w ≤ (25 / 16)) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 64*w - 99
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 100 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        14266206*v +
        13883955*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        54106750*v^3 +
        62212377*u*v^2 +
        52503629*u^2*v +
        45051199*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (25 / 16) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 16*w - 25
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 26 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        3470988*v +
        3088737*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        703924*v^3 +
        7277395*u*v^2 +
        35532697*u^2*v +
        29612423*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 8*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 14 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        1544368*v +
        1162117*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        3701552*v^3 +
        24430799*u*v^2 +
        50281577*u^2*v +
        30205527*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        581058*v +
        198807*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        3775690*v^3 +
        21410821*u*v^2 +
        38736685*u^2*v +
        21754751*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        24318674599*v^3 +
        391757116889*u*v^2 +
        357545362689*u^2*v +
        55826376963*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        212343*v^2 +
        887352*u*v +
        624703*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1003024*v^4 +
        4075930*u*v^3 +
        6575815*u^2*v^2 +
        5126467*u^3*v +
        1648711*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        624703*v^2 +
        1611460*u*v +
        936451*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1648711*v^4 +
        8063221*u*v^3 +
        15386077*u^2*v^2 +
        13468478*u^3*v +
        4522064*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 5 ≤ w) (hr : w ≤ 6) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        936451*v^2 +
        2134344*u*v +
        1147587*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        4522064*v^4 +
        22708034*u*v^3 +
        43104745*u^2*v^2 +
        36565399*u^3*v +
        11671777*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : 6 ≤ w) (hr : w ≤ 7) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 1*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 7 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        1147587*v^2 +
        2456004*u*v +
        1258111*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        11671777*v^4 +
        56808817*u*v^3 +
        103834999*u^2*v^2 +
        84423022*u^3*v +
        25750216*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : 7 ≤ w) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 1*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 25153) (by norm_num)
  · calc
      0 < (1007935028260 +
        1717631862472*u +
        632779001168*u^2 +
        65719456564*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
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

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        6513631*v +
        6131380*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        51199*v^3 +
        19010109*u*v^2 +
        24916573*u^2*v +
        6610860*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (1 / 8) ≤ w) (hr : w ≤ (3 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (4 +
        12262761*v^2 +
        22996518*u*v +
        10758910*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16 +
        6610860*v^4 +
        16275454*u*v^3 +
        14250422*u^2*v^2 +
        5227482*u^3*v +
        691960*u^4) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (3 / 8) ≤ w) (hr : w ≤ (1 / 2)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        43035643*v^2 +
        83113890*u*v +
        40103400*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        5535687*v^4 +
        12304180*u*v^3 +
        9137890*u^2*v^2 +
        2816772*u^3*v +
        472528*u^4) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (1 / 2) ≤ w) (hr : w ≤ (5 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        40103400*v^2 +
        77299710*u*v +
        37221463*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        472528*v^4 +
        963452*u*v^3 +
        3577930*u^2*v^2 +
        5567012*u^3*v +
        2505159*u^4) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (5 / 8) ≤ w) (hr : w ≤ (9 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (16 +
        4652682*v^2 +
        7876972*u*v +
        3274596*u^2) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        313144*v^4 +
        3479388*u*v^3 +
        12374996*u^2*v^2 +
        11660468*u^3*v +
        3256612*u^4) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (9 / 8) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (16 +
        3274596*v^2 +
        5221412*u*v +
        1997122*u^2) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        3256612*v^4 +
        14392428*u*v^3 +
        20570876*u^2*v^2 +
        10306564*u^3*v +
        1676400*u^4) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (15 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 15 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (4 +
        3994245*v^2 +
        6761322*u*v +
        2792230*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16 +
        1676400*v^4 +
        4905118*u*v^3 +
        4584350*u^2*v^2 +
        1475850*u^3*v +
        170524*u^4) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (15 / 8) ≤ w) (hr : w ≤ 2) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 15
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 16 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        11168923*v^2 +
        19984122*u*v +
        8840352*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1364199*v^4 +
        2281780*u*v^3 +
        1020034*u^2*v^2 +
        1169652*u^3*v +
        1092352*u^4) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (17 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 16
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 17 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        8840352*v^2 +
        15377286*u*v +
        6562087*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1092352*v^4 +
        7569164*u*v^3 +
        20218570*u^2*v^2 +
        22717796*u^3*v +
        9001191*u^4) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (19 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 19 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (4 +
        1640521*v^2 +
        2154486*u*v +
        539118*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16 +
        1125148*v^4 +
        7822334*u*v^3 +
        19752278*u^2*v^2 +
        21257498*u^3*v +
        8252712*u^4) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (19 / 8) ≤ w) (hr : w ≤ (5 / 2)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 19
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 20 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        2156475*v^2 +
        2160450*u*v +
        29128*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        66021703*v^4 +
        311100212*u*v^3 +
        548162530*u^2*v^2 +
        428031812*u^3*v +
        124972944*u^4) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ (21 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        392824498367*v^3 +
        1419718906669*u*v^2 +
        1152096993345*u^2*v +
        141632449184*u^3) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (21 / 8) ≤ w) (hr : w ≤ (23 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 21
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 23 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (4 +
        1016638*v^2 +
        6036440*u*v +
        4919190*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16 +
        86137416*v^4 +
        205574232*u*v^3 +
        144197584*u^2*v^2 +
        26001432*u^3*v +
        1643112*u^4) / 65536 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (23 / 8) ≤ w) (hr : w ≤ (47 / 16)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 16*w - 46
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 47 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        19676763*v^2 +
        43155466*u*v +
        23453550*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        26289807*v^4 +
        27443292*u*v^3 +
        642994*u^2*v^2 +
        26962612*u^3*v +
        27498256*u^4) / 65536 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (47 / 16) ≤ w) (hr : w ≤ 3) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 16*w - 47
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 48 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        23453550*v^2 +
        50658734*u*v +
        27180031*u^2) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        27498256*v^4 +
        193023436*u*v^3 +
        498825466*u^2*v^2 +
        531521532*u^3*v +
        198246399*u^4) / 65536 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ (25 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 24
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 25 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (1 +
        6795007*v^2 +
        15440678*u*v +
        8620518*u^2) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        12390399*v^4 +
        82244604*u*v^3 +
        195826234*u^2*v^2 +
        196004500*u^3*v +
        70057624*u^4) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (25 / 8) ≤ w) (hr : w ≤ (33 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 25
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (64 +
        8620518*v^2 +
        31643900*u*v +
        21413590*u^2) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        70057624*v^4 +
        954038464*u*v^3 +
        4243912240*u^2*v^2 +
        6737867904*u^3*v +
        3480963192*u^4) / 16777216 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (33 / 8) ≤ w) (hr : w ≤ (41 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 41 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (64 +
        21413590*v^2 +
        54010460*u*v +
        30987078*u^2) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        3480963192*v^4 +
        21109837632*u*v^3 +
        47359821424*u^2*v^2 +
        46558017792*u^3*v +
        16930097496*u^4) / 16777216 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (41 / 8) ≤ w) (hr : w ≤ (49 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 41
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 49 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (64 +
        30987078*v^2 +
        69937852*u*v +
        37340982*u^2) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        16930097496*v^4 +
        88882762176*u*v^3 +
        174334054576*u^2*v^2 +
        151396354432*u^3*v +
        49117991224*u^4) / 16777216 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (49 / 8) ≤ w) (hr : w ≤ (57 / 8)) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 49
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 57 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25153) (by norm_num)
  · calc
      0 < (64 +
        37340982*v^2 +
        79426076*u*v +
        40475302*u^2) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        49117991224*v^4 +
        241547575360*u*v^3 +
        444787717360*u^2*v^2 +
        363472922112*u^3*v +
        111217815576*u^4) / 16777216 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_19 (w : ℝ) (hl : (57 / 8) ≤ w) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  let u : ℝ := 8*w - 57
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 25153) (by norm_num)
  · calc
      0 < (144901445283309 +
        30062515396647*u +
        1314847594759*u^2 +
        16429864141*u^3) / 128 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (1 / 8) ≤ w) :
    Under 0 ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3) ((-1628408) + 764502*w) 25153 ((w - (1 / 8))^2) (w^2) := by
  rcases le_total w ((5 / 2) : ℝ) with l0 | r0
  · rcases le_total w ((13 / 8) : ℝ) with l1 | r1
    · rcases le_total w ((1 / 2) : ℝ) with l2 | r2
      · rcases le_total w ((3 / 8) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((5 / 8) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · rcases le_total w ((9 / 8) : ℝ) with l4 | r4
          · exact checkstrip_3 w r3 l4
          · exact checkstrip_4 w r4 l1
    · rcases le_total w (2 : ℝ) with l2 | r2
      · rcases le_total w ((15 / 8) : ℝ) with l3 | r3
        · exact checkstrip_5 w r1 l3
        · exact checkstrip_6 w r3 l2
      · rcases le_total w ((17 / 8) : ℝ) with l3 | r3
        · exact checkstrip_7 w r2 l3
        · rcases le_total w ((19 / 8) : ℝ) with l4 | r4
          · exact checkstrip_8 w r3 l4
          · exact checkstrip_9 w r4 l0
  · rcases le_total w ((25 / 8) : ℝ) with l1 | r1
    · rcases le_total w ((23 / 8) : ℝ) with l2 | r2
      · rcases le_total w ((21 / 8) : ℝ) with l3 | r3
        · exact checkstrip_10 w r0 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((47 / 16) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · rcases le_total w (3 : ℝ) with l4 | r4
          · exact checkstrip_13 w r3 l4
          · exact checkstrip_14 w r4 l1
    · rcases le_total w ((41 / 8) : ℝ) with l2 | r2
      · rcases le_total w ((33 / 8) : ℝ) with l3 | r3
        · exact checkstrip_15 w r1 l3
        · exact checkstrip_16 w r3 l2
      · rcases le_total w ((49 / 8) : ℝ) with l3 | r3
        · exact checkstrip_17 w r2 l3
        · rcases le_total w ((57 / 8) : ℝ) with l4 | r4
          · exact checkstrip_18 w r3 l4
          · exact checkstrip_19 w r4

theorem certifiedRow : TotalProof (1 / 2) (548373 / 4000000) := by
  refine ⟨-100, -294633, 1618756, -653197, -1628408, 764502, 25153, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (1 / 2)) (K := 25153)
    (P := fun w => ((-100) + (-294633)*w + 1618756*w^2 + (-653197)*w^3))
    (B := fun w => ((-1628408) + 764502*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((1 / 2) : ℝ)^2/2 = (1 / 8) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((1 / 2) : ℝ)^2/2 = (1 / 8) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T1_2
end
