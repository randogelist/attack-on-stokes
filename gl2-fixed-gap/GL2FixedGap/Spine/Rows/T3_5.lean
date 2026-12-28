import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T3_5

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        1633774*v +
        888910*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1000099*v^3 +
        3409009*u*v^2 +
        2183380*u^2*v +
        392398*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 2*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        888910*v +
        516478*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1569595*v^3 +
        2696413*u*v^2 +
        903484*u^2*v +
        85630*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 8*w - 12
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        516478*v +
        423370*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1370095*v^3 +
        1523909*u*v^2 +
        83868*u^2*v +
        7295*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (53 / 32)) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 32*w - 52
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 53 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        423370*v +
        400093*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        466943*v^3 +
        409101*u*v^2 +
        4929605*u^2*v +
        5064688*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (53 / 32) ≤ w) (hr : w ≤ (27 / 16)) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 32*w - 53
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 54 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        400093*v +
        376816*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        5064688*v^3 +
        25458523*u*v^2 +
        41466937*u^2*v +
        21150343*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (27 / 16) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 16*w - 27
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 28 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        376816*v +
        330262*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2643792*v^3 +
        13427399*u*v^2 +
        21911261*u^2*v +
        11204895*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        330262*v +
        144046*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        350152*v^3 +
        2513384*u*v^2 +
        5586093*u^2*v +
        3577343*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        3654208222*v^3 +
        365970629514*u*v^2 +
        392444836462*u^2*v +
        97574020514*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        109650*v^2 +
        636720*u*v +
        472496*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1004116*v^4 +
        3941504*u*v^3 +
        6130324*u^2*v^2 +
        4653108*u^3*v +
        1487459*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        472496*v^2 +
        1253264*u*v +
        726194*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1487459*v^4 +
        7246564*u*v^3 +
        13910692*u^2*v^2 +
        12341184*u^3*v +
        4216884*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : 5 ≤ w) (hr : w ≤ 6) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (1 +
        726194*v^2 +
        1651512*u*v +
        870744*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        4216884*v^4 +
        21393888*u*v^3 +
        41068804*u^2*v^2 +
        35242284*u^3*v +
        11377771*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 6 ≤ w) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 1*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 27287) (by norm_num)
  · calc
      0 < (483664203231 +
        964126678160*u +
        480813466228*u^2 +
        67445605344*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  rcases le_total w ((7 / 4) : ℝ) with l0 | r0
  · rcases le_total w ((13 / 8) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((53 / 32) : ℝ) with l2 | r2
      · exact checkcap_3 w r1 l2
      · rcases le_total w ((27 / 16) : ℝ) with l3 | r3
        · exact checkcap_4 w r2 l3
        · exact checkcap_5 w r3 l0
  · rcases le_total w (4 : ℝ) with l1 | r1
    · rcases le_total w (2 : ℝ) with l2 | r2
      · exact checkcap_6 w r0 l2
      · rcases le_total w (3 : ℝ) with l3 | r3
        · exact checkcap_7 w r2 l3
        · exact checkcap_8 w r3 l1
    · rcases le_total w (5 : ℝ) with l2 | r2
      · exact checkcap_9 w r1 l2
      · rcases le_total w (6 : ℝ) with l3 | r3
        · exact checkcap_10 w r2 l3
        · exact checkcap_11 w r3

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (9 / 50)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  let u : ℝ := 50*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (9 +
        40844374*v +
        37492486*u) / 225 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (729 +
        6249999*v^3 +
        4616759997*u*v^2 +
        5905229472*u^2*v +
        1519954230*u^3) / 45562500 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (9 / 50)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (9 / 50) ≤ w) (hr : w ≤ (17 / 25)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 34 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        74984973*v^2 +
        131348346*u*v +
        57045548*u^2) / 31250 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        6079816923*v^4 +
        9370747892*u*v^3 +
        4073317138*u^2*v^2 +
        386908292*u^3*v +
        30881498*u^4) / 97656250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (17 / 25) ≤ w) (hr : w ≤ (161 / 200)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 136
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 161 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        912728783*v^2 +
        1756428566*u*v +
        844381958*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        7905663743*v^4 +
        14766187772*u*v^3 +
        46430680858*u^2*v^2 +
        71140203372*u^3*v +
        31996405918*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (161 / 200) ≤ w) (hr : w ≤ (93 / 100)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 161
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 186 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        844381958*v^2 +
        1621099266*u*v +
        777399483*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        31996405918*v^4 +
        184831043972*u*v^3 +
        387503202658*u^2*v^2 +
        341159084572*u^3*v +
        106916879343*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (93 / 100) ≤ w) (hr : w ≤ (59 / 50)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 100*w - 93
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 118 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        194349870*v^2 +
        355549590*u*v +
        161881895*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        6682304958*v^4 +
        37542773932*u*v^3 +
        73916298298*u^2*v^2 +
        59116307132*u^3*v +
        16486837183*u^4) / 1562500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (59 / 50) ≤ w) (hr : w ≤ (42 / 25)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 59
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 84 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        40470473*v^2 +
        65048046*u*v +
        25259748*u^2) / 31250 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        1030427323*v^4 +
        4975589492*u*v^3 +
        7616304538*u^2*v^2 +
        3871674892*u^3*v +
        626891898*u^4) / 97656250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (42 / 25) ≤ w) (hr : w ≤ (193 / 100)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 100*w - 168
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 193 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        101038995*v^2 +
        173020890*u*v +
        72664070*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        10030270383*v^4 +
        29208223132*u*v^3 +
        26493572098*u^2*v^2 +
        7782681332*u^3*v +
        893421358*u^4) / 1562500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (193 / 100) ≤ w) (hr : w ≤ (411 / 200)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 386
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 411 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        290656283*v^2 +
        525927066*u*v +
        235952958*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        14294741743*v^4 +
        23506999772*u*v^3 +
        18776773858*u^2*v^2 +
        32220640372*u^3*v +
        23082483918*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (411 / 200) ≤ w) (hr : w ≤ (109 / 50)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 411
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 436 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        235952958*v^2 +
        417884766*u*v +
        182613983*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        23082483918*v^4 +
        152439230972*u*v^3 +
        379432545658*u^2*v^2 +
        403591896572*u^3*v +
        153942457343*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (109 / 50) ≤ w) (hr : w ≤ (243 / 100)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 100*w - 218
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 243 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        45653495*v^2 +
        64978590*u*v +
        20007270*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        9621403583*v^4 +
        65007855932*u*v^3 +
        160373046298*u^2*v^2 +
        169918139132*u^3*v +
        65357904558*u^4) / 1562500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (243 / 100) ≤ w) (hr : w ≤ (511 / 200)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 486
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 511 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        80029083*v^2 +
        110130066*u*v +
        30783158*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        1045726472943*v^4 +
        4915013724572*u*v^3 +
        8641746561058*u^2*v^2 +
        6736188715172*u^3*v +
        1964155765118*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (511 / 200) ≤ w) (hr : w ≤ (67 / 25)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 511
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 536 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 27287) (by norm_num)
  · calc
      0 < (15625 +
        467278850192501*v^3 +
        3047470517366778*u*v^2 +
        3848429230241053*u^2*v +
        1301169987551151*u^3) / 3906250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (67 / 25) ≤ w) (hr : w ≤ (561 / 200)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 536
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 561 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 27287) (by norm_num)
  · calc
      0 < (15625 +
        1301169987551151*v^3 +
        3958590695065853*u*v^2 +
        3267793447016378*u^2*v +
        643305163986051*u^3) / 3906250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (561 / 200) ≤ w) (hr : w ≤ (293 / 100)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 561
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 586 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        523578472*v^2 +
        2143916594*u*v +
        1603283747*u^2) / 12500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        47767166774166*v^4 +
        154709769361364*u*v^3 +
        183012216165346*u^2*v^2 +
        93523866780764*u^3*v +
        17464912186991*u^4) / 625000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (293 / 100) ≤ w) (hr : w ≤ (611 / 200)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 586
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 611 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        1603283747*v^2 +
        4269218394*u*v +
        2648880272*u^2) / 12500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        17464912186991*v^4 +
        46195430715164*u*v^3 +
        41026907968546*u^2*v^2 +
        13929883914564*u^3*v +
        1644153458566*u^4) / 625000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : (611 / 200) ≤ w) (hr : w ≤ (1247 / 400)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 400*w - 1222
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1247 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        10595521091*v^2 +
        23248126482*u*v +
        12635551016*u^2) / 50000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        26306455337071*v^4 +
        46399660705884*u*v^3 +
        17768958000226*u^2*v^2 +
        2855449856084*u^3*v +
        5190356209046*u^4) / 10000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (1247 / 400) ≤ w) (hr : w ≤ (159 / 50)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 400*w - 1247
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1272 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (625 +
        12635551016*v^2 +
        27294077582*u*v +
        14641472191*u^2) / 50000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        5190356209046*v^4 +
        38667399816284*u*v^3 +
        125204807880826*u^2*v^2 +
        156502171711484*u^3*v +
        64785066422271*u^4) / 10000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (159 / 50) ≤ w) (hr : w ≤ (209 / 50)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 159
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 209 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (2500 +
        228773002*v^2 +
        954762704*u*v +
        657772202*u^2) / 3125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        15816666606*v^4 +
        464196721024*u*v^3 +
        4073233368436*u^2*v^2 +
        8193109740224*u^3*v +
        4738800176206*u^4) / 39062500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (209 / 50) ≤ w) (hr : w ≤ (259 / 50)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 209
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 259 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (2500 +
        657772202*v^2 +
        1676326104*u*v +
        950336402*u^2) / 3125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        4738800176206*v^4 +
        29717291669424*u*v^3 +
        68645779156036*u^2*v^2 +
        69153025508624*u^3*v +
        25656281595806*u^4) / 39062500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (259 / 50) ≤ w) (hr : w ≤ (309 / 50)) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 259
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 309 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 27287) (by norm_num)
  · calc
      0 < (2500 +
        950336402*v^2 +
        2125019504*u*v +
        1106465602*u^2) / 3125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        25656281595806*v^4 +
        136097227257824*u*v^3 +
        269478384403636*u^2*v^2 +
        236030529917024*u^3*v +
        77163634925406*u^4) / 39062500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_19 (w : ℝ) (hl : (309 / 50) ≤ w) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 309
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 27287) (by norm_num)
  · calc
      0 < (8812979755874272 +
        357429762137974*u +
        3232713081961*u^2 +
        8430700668*u^3) / 15625 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (9 / 50) ≤ w) :
    Under 0 ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3) ((-1633775) + 744864*w) 27287 ((w - (9 / 50))^2) (w^2) := by
  rcases le_total w ((511 / 200) : ℝ) with l0 | r0
  · rcases le_total w ((42 / 25) : ℝ) with l1 | r1
    · rcases le_total w ((161 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((17 / 25) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((93 / 100) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · rcases le_total w ((59 / 50) : ℝ) with l4 | r4
          · exact checkstrip_3 w r3 l4
          · exact checkstrip_4 w r4 l1
    · rcases le_total w ((411 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((193 / 100) : ℝ) with l3 | r3
        · exact checkstrip_5 w r1 l3
        · exact checkstrip_6 w r3 l2
      · rcases le_total w ((109 / 50) : ℝ) with l3 | r3
        · exact checkstrip_7 w r2 l3
        · rcases le_total w ((243 / 100) : ℝ) with l4 | r4
          · exact checkstrip_8 w r3 l4
          · exact checkstrip_9 w r4 l0
  · rcases le_total w ((1247 / 400) : ℝ) with l1 | r1
    · rcases le_total w ((561 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((67 / 25) : ℝ) with l3 | r3
        · exact checkstrip_10 w r0 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((293 / 100) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · rcases le_total w ((611 / 200) : ℝ) with l4 | r4
          · exact checkstrip_13 w r3 l4
          · exact checkstrip_14 w r4 l1
    · rcases le_total w ((209 / 50) : ℝ) with l2 | r2
      · rcases le_total w ((159 / 50) : ℝ) with l3 | r3
        · exact checkstrip_15 w r1 l3
        · exact checkstrip_16 w r3 l2
      · rcases le_total w ((259 / 50) : ℝ) with l3 | r3
        · exact checkstrip_17 w r2 l3
        · rcases le_total w ((309 / 50) : ℝ) with l4 | r4
          · exact checkstrip_18 w r3 l4
          · exact checkstrip_19 w r4

theorem certifiedRow : TotalProof (3 / 5) (360810 / 4000000) := by
  refine ⟨-100, -408712, 1634341, -617928, -1633775, 744864, 27287, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (3 / 5)) (K := 27287)
    (P := fun w => ((-100) + (-408712)*w + 1634341*w^2 + (-617928)*w^3))
    (B := fun w => ((-1633775) + 744864*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((3 / 5) : ℝ)^2/2 = (9 / 50) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((3 / 5) : ℝ)^2/2 = (9 / 50) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T3_5
end
