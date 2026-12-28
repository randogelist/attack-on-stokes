import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T1_3

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        2047719*v +
        809033*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1142895*v^3 +
        2866150*u*v^2 +
        1476543*u^2*v +
        216488*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (5 / 4)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 4*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        1618067*v +
        998724*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        865955*v^3 +
        1770786*u*v^2 +
        1084339*u^2*v +
        208458*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (5 / 4) ≤ w) (hr : w ≤ (11 / 8)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 8*w - 10
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        1997449*v +
        1378106*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        833835*v^3 +
        1583575*u*v^2 +
        893127*u^2*v +
        157862*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (11 / 8) ≤ w) (hr : w ≤ (23 / 16)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 16*w - 22
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 23 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        2756213*v +
        2136870*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1262903*v^3 +
        2110545*u*v^2 +
        974195*u^2*v +
        141028*u^3) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (23 / 16) ≤ w) (hr : w ≤ (47 / 32)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 32*w - 46
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 47 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        4273741*v +
        3654398*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1128231*v^3 +
        1180249*u*v^2 +
        146283*u^2*v +
        108740*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (47 / 32) ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 32*w - 47
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 48 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        3654398*v +
        3035055*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        108740*v^3 +
        506157*u*v^2 +
        1899997*u^2*v +
        1517055*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 8*w - 12
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        758763*v +
        139420*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        23703*v^3 +
        236807*u*v^2 +
        716837*u^2*v +
        518208*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 8*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 14 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        302226548074*v^3 +
        1599412982816*u*v^2 +
        2130628925829*u^2*v +
        842427470987*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        210606867746*v^3 +
        830147346804*u*v^2 +
        893911634489*u^2*v +
        292341115231*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 2*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        73085278807*v^3 +
        210811692023*u*v^2 +
        121714971144*u^2*v +
        19928477528*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ (11 / 4)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 4*w - 10
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        79713910115*v^3 +
        115282653225*u*v^2 +
        18590758424*u^2*v +
        991975114*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : (11 / 4) ≤ w) (hr : w ≤ (89 / 32)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 32*w - 88
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 89 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        63486407359*v^3 +
        65540557421*u*v^2 +
        21698954484*u^2*v +
        21891049397*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : (89 / 32) ≤ w) (hr : w ≤ (45 / 16)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 32*w - 89
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 90 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        21891049397*v^3 +
        109647341898*u*v^2 +
        241437332249*u^2*v +
        155927284723*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : (45 / 16) ≤ w) (hr : w ≤ (23 / 8)) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 16*w - 45
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 46 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        38981821180*v^3 +
        230117724500*u*v^2 +
        437844517029*u^2*v +
        251201103659*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_14 (w : ℝ) (hl : (23 / 8) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 8*w - 23
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 24 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        62800275914*v^3 +
        346280224716*u*v^2 +
        612191623109*u^2*v +
        337696654207*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_15 (w : ℝ) (hl : 3 ≤ w) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 155181) (by norm_num)
  · calc
      0 < (21106040888 +
        200449169756*u +
        539947764476*u^2 +
        287519356800*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  rcases le_total w ((7 / 4) : ℝ) with l0 | r0
  · rcases le_total w ((23 / 16) : ℝ) with l1 | r1
    · rcases le_total w ((5 / 4) : ℝ) with l2 | r2
      · rcases le_total w (1 : ℝ) with l3 | r3
        · exact checkcap_0 w hl l3
        · exact checkcap_1 w r3 l2
      · rcases le_total w ((11 / 8) : ℝ) with l3 | r3
        · exact checkcap_2 w r2 l3
        · exact checkcap_3 w r3 l1
    · rcases le_total w ((3 / 2) : ℝ) with l2 | r2
      · rcases le_total w ((47 / 32) : ℝ) with l3 | r3
        · exact checkcap_4 w r1 l3
        · exact checkcap_5 w r3 l2
      · rcases le_total w ((13 / 8) : ℝ) with l3 | r3
        · exact checkcap_6 w r2 l3
        · exact checkcap_7 w r3 l0
  · rcases le_total w ((89 / 32) : ℝ) with l1 | r1
    · rcases le_total w ((5 / 2) : ℝ) with l2 | r2
      · rcases le_total w (2 : ℝ) with l3 | r3
        · exact checkcap_8 w r0 l3
        · exact checkcap_9 w r3 l2
      · rcases le_total w ((11 / 4) : ℝ) with l3 | r3
        · exact checkcap_10 w r2 l3
        · exact checkcap_11 w r3 l1
    · rcases le_total w ((23 / 8) : ℝ) with l2 | r2
      · rcases le_total w ((45 / 16) : ℝ) with l3 | r3
        · exact checkcap_12 w r1 l3
        · exact checkcap_13 w r3 l2
      · rcases le_total w (3 : ℝ) with l3 | r3
        · exact checkcap_14 w r2 l3
        · exact checkcap_15 w r3

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 18)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  let u : ℝ := 18*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 18*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (1 +
        18429479*v +
        17810136*u) / 9 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        69447455*v^3 +
        193153920*u*v^2 +
        176724867*u^2*v +
        53057002*u^3) / 486 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 18)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (1 / 18) ≤ w) (hr : w ≤ (11 / 36)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 36*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 36*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        142481095*v^2 +
        262665842*u*v +
        121581376*u^2) / 5832 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        6791296383*v^4 +
        17054161596*u*v^3 +
        15193183338*u^2*v^2 +
        5635295028*u^3*v +
        742685886*u^4) / 408146688 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (11 / 36) ≤ w) (hr : w ≤ (31 / 72)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 72*w - 22
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 31 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        486325507*v^2 +
        933644834*u*v +
        448715956*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        11882974191*v^4 +
        26215484892*u*v^3 +
        18322263810*u^2*v^2 +
        4324096788*u^3*v +
        372052662*u^4) / 6530347008 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (31 / 72) ≤ w) (hr : w ≤ (133 / 288)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 288*w - 124
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 133 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        7179455311*v^2 +
        14214058934*u*v +
        7036000252*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        95245481727*v^4 +
        199485213948*u*v^3 +
        148299382170*u^2*v^2 +
        74904901452*u^3*v +
        30882960486*u^4) / 1671768834048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (133 / 288) ≤ w) (hr : w ≤ (71 / 144)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 288*w - 133
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 142 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        7036000252*v^2 +
        13929942074*u*v +
        6895338451*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        30882960486*v^4 +
        172158782436*u*v^3 +
        440061025122*u^2*v^2 +
        483108232860*u^3*v +
        184360738671*u^4) / 1671768834048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (71 / 144) ≤ w) (hr : w ≤ (5 / 9)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 144*w - 71
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 80 - 144*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        1723834612*v^2 +
        3378036638*u*v +
        1655598655*u^2) / 93312 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        11522546166*v^4 +
        77882024892*u*v^3 +
        188735987322*u^2*v^2 +
        187956846588*u^3*v +
        65618046975*u^4) / 104485552128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (5 / 9) ≤ w) (hr : w ≤ (19 / 18)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 18*w - 10
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 19 - 18*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        25868728*v^2 +
        43382540*u*v +
        18910441*u^2) / 1458 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        16020030*v^4 +
        209617896*u*v^3 +
        822948030*u^2*v^2 +
        855072228*u^3*v +
        263431047*u^4) / 25509168 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (19 / 18) ≤ w) (hr : w ≤ (37 / 18)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 18*w - 19
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 37 - 18*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (324 +
        9455220*v^2 +
        13348782*u*v +
        6686820*u^2) / 2916 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (104976 +
        32928880*v^4 +
        181378510*u*v^3 +
        265721064*u^2*v^2 +
        43807786*u^3*v +
        1954318*u^4) / 51018336 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (37 / 18) ≤ w) (hr : w ≤ (305 / 144)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 144*w - 296
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 305 - 144*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        855913087*v^2 +
        1712025038*u*v +
        857508580*u^2) / 93312 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        64039124991*v^4 +
        182447927292*u*v^3 +
        181800054522*u^2*v^2 +
        74224487388*u^3*v +
        10870944150*u^4) / 104485552128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (305 / 144) ≤ w) (hr : w ≤ (619 / 288)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 288*w - 610
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 619 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        3430034323*v^2 +
        6866052890*u*v +
        3437415196*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        173935106415*v^4 +
        449814739356*u*v^3 +
        403242608610*u^2*v^2 +
        156706417188*u^3*v +
        29381150502*u^4) / 1671768834048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (619 / 288) ≤ w) (hr : w ≤ (157 / 72)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 288*w - 619
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 628 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        3437415196*v^2 +
        6883607894*u*v +
        3447589327*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        29381150502*v^4 +
        78342786828*u*v^3 +
        168151717530*u^2*v^2 +
        222875504892*u^3*v +
        103723132671*u^4) / 1671768834048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (157 / 72) ≤ w) (hr : w ≤ (83 / 36)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 72*w - 157
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 166 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        215474332*v^2 +
        433841354*u*v +
        219763651*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        405168486*v^4 +
        4620939972*u*v^3 +
        19048308930*u^2*v^2 +
        26911137948*u^3*v +
        12116309487*u^4) / 6530347008 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (83 / 36) ≤ w) (hr : w ≤ (23 / 9)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 36*w - 83
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 92 - 36*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        54940912*v^2 +
        112724798*u*v +
        59180515*u^2) / 5832 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        757269342*v^4 +
        5723339868*u*v^3 +
        15379591554*u^2*v^2 +
        17221991868*u^3*v +
        6846179823*u^4) / 408146688 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (23 / 9) ≤ w) (hr : w ≤ (55 / 18)) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 18*w - 46
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 55 - 18*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (81 +
        14795128*v^2 +
        32408372*u*v +
        19009873*u^2) / 1458 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        427886238*v^4 +
        2981885880*u*v^3 +
        7576013934*u^2*v^2 +
        8295208644*u^3*v +
        3310903335*u^4) / 25509168 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (55 / 18) ≤ w) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  let u : ℝ := 18*w - 55
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_left (K := 155181) (by norm_num)
  · calc
      0 < (57029622 +
        1870458*u +
        51727*u^2) / 54 := by positivity
      _ = _ := by
        dsimp only [u]
        ring
  · calc
      0 < (29798130024 +
        4948404696*u +
        283978668*u^2 +
        6520116*u^3 +
        51727*u^4) / 34992 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (1 / 18) ≤ w) :
    Under 0 ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3) ((-2047720) + 1238686*w) 155181 ((w - (1 / 18))^2) (w^2) := by
  rcases le_total w ((37 / 18) : ℝ) with l0 | r0
  · rcases le_total w ((133 / 288) : ℝ) with l1 | r1
    · rcases le_total w ((11 / 36) : ℝ) with l2 | r2
      · exact checkstrip_0 w hl l2
      · rcases le_total w ((31 / 72) : ℝ) with l3 | r3
        · exact checkstrip_1 w r2 l3
        · exact checkstrip_2 w r3 l1
    · rcases le_total w ((5 / 9) : ℝ) with l2 | r2
      · rcases le_total w ((71 / 144) : ℝ) with l3 | r3
        · exact checkstrip_3 w r1 l3
        · exact checkstrip_4 w r3 l2
      · rcases le_total w ((19 / 18) : ℝ) with l3 | r3
        · exact checkstrip_5 w r2 l3
        · exact checkstrip_6 w r3 l0
  · rcases le_total w ((157 / 72) : ℝ) with l1 | r1
    · rcases le_total w ((305 / 144) : ℝ) with l2 | r2
      · exact checkstrip_7 w r0 l2
      · rcases le_total w ((619 / 288) : ℝ) with l3 | r3
        · exact checkstrip_8 w r2 l3
        · exact checkstrip_9 w r3 l1
    · rcases le_total w ((23 / 9) : ℝ) with l2 | r2
      · rcases le_total w ((83 / 36) : ℝ) with l3 | r3
        · exact checkstrip_10 w r1 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((55 / 18) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · exact checkstrip_13 w r3

theorem certifiedRow : TotalProof (1 / 3) (781500 / 4000000) := by
  refine ⟨-142896, 562535, 827072, -463200, -2047720, 1238686, 155181, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (1 / 3)) (K := 155181)
    (P := fun w => ((-142896) + 562535*w + 827072*w^2 + (-463200)*w^3))
    (B := fun w => ((-2047720) + 1238686*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((1 / 3) : ℝ)^2/2 = (1 / 18) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((1 / 3) : ℝ)^2/2 = (1 / 18) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T1_3
end
