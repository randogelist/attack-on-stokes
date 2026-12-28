import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T2_5

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        1600204*v +
        833122*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1012502*v^3 +
        3177776*u*v^2 +
        1802757*u^2*v +
        285416*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 2*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        833122*v +
        449581*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2283335*v^3 +
        3063969*u*v^2 +
        134953*u^2*v +
        2252*u^3) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (97 / 64)) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 64*w - 96
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 97 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        14386623*v +
        14003082*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        73826303*v^3 +
        90205181*u*v^2 +
        48557661*u^2*v +
        32826716*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (97 / 64) ≤ w) (hr : w ≤ (49 / 32)) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 64*w - 97
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 98 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        14003082*v +
        13619541*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        32826716*v^3 +
        148402635*u*v^2 +
        289895129*u^2*v +
        174967143*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (49 / 32) ≤ w) (hr : w ≤ (25 / 16)) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 32*w - 49
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 50 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        6809770*v +
        6426229*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        21870892*v^3 +
        124364251*u*v^2 +
        229872729*u^2*v +
        128027303*u^3) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (25 / 16) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 16*w - 25
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 26 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        3213114*v +
        2829573*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        16003412*v^3 +
        86562531*u*v^2 +
        149465177*u^2*v +
        79553991*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 8*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 14 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        1414786*v +
        1031245*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        9944248*v^3 +
        52131943*u*v^2 +
        87578217*u^2*v +
        46038455*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        515622*v +
        132081*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        5754806*v^3 +
        29898705*u*v^2 +
        50078429*u^2*v +
        26582463*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        37401298666*v^3 +
        399968782602*u*v^2 +
        337849799814*u^2*v +
        40430683162*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        248574*v^2 +
        962586*u*v +
        663738*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1016630*v^4 +
        4214059*u*v^3 +
        6912370*u^2*v^2 +
        5431578*u^3*v +
        1741774*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        663738*v^2 +
        1692366*u*v +
        978354*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1741774*v^4 +
        8502614*u*v^3 +
        16125478*u^2*v^2 +
        13993253*u^3*v +
        4653752*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 5 ≤ w) (hr : w ≤ 6) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        978354*v^2 +
        2221050*u*v +
        1192422*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        4653752*v^4 +
        23236763*u*v^3 +
        43856008*u^2*v^2 +
        37000326*u^3*v +
        11752466*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : 6 ≤ w) (hr : w ≤ 7) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 1*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 7 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (1 +
        1192422*v^2 +
        2548638*u*v +
        1305942*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        11752466*v^4 +
        57019402*u*v^3 +
        103913236*u^2*v^2 +
        84262269*u^3*v +
        25641106*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : 7 ≤ w) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 1*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 25137) (by norm_num)
  · calc
      0 < (872674907387 +
        1675053738984*u +
        627341639868*u^2 +
        65148367284*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  rcases le_total w ((7 / 4) : ℝ) with l0 | r0
  · rcases le_total w ((97 / 64) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((25 / 16) : ℝ) with l2 | r2
      · rcases le_total w ((49 / 32) : ℝ) with l3 | r3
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

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (2 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  let u : ℝ := 25*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 25*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (2 +
        40005124*v +
        38470960*u) / 50 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (8 +
        195359374*v^3 +
        761415622*u*v^2 +
        785224222*u^2*v +
        224351438*u^3) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (2 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (2 / 25) ≤ w) (hr : w ≤ (33 / 100)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 100*w - 8
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        307767687*v^2 +
        577181274*u*v +
        270042012*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        57433968383*v^4 +
        139999947132*u*v^3 +
        120159371098*u^2*v^2 +
        42607961832*u^3*v +
        5407335108*u^4) / 1562500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (33 / 100) ≤ w) (hr : w ≤ (91 / 200)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 200*w - 66
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 91 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        1080168051*v^2 +
        2086141602*u*v +
        1006601976*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        86517361743*v^4 +
        178240475772*u*v^3 +
        114735241858*u^2*v^2 +
        29067003372*u^3*v +
        6447641168*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (91 / 200) ≤ w) (hr : w ≤ (29 / 50)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 200*w - 91
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 116 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        1006601976*v^2 +
        1940266302*u*v +
        934292751*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        6447641168*v^4 +
        22514125972*u*v^3 +
        95076609658*u^2*v^2 +
        138220968572*u^3*v +
        59603609343*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (29 / 50) ≤ w) (hr : w ≤ (27 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 50*w - 29
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 54 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        58393296*v^2 +
        98866392*u*v +
        41101521*u^2) / 31250 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        232826598*v^4 +
        2496829342*u*v^3 +
        8470738438*u^2*v^2 +
        8229951492*u^3*v +
        2415981423*u^4) / 97656250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (27 / 25) ≤ w) (hr : w ≤ (79 / 50)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 50*w - 54
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 79 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        41101521*v^2 +
        65539692*u*v +
        25066596*u^2) / 31250 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        2415981423*v^4 +
        11097899892*u*v^3 +
        17074583638*u^2*v^2 +
        9938112042*u^3*v +
        1938212498*u^4) / 97656250000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (79 / 50) ≤ w) (hr : w ≤ (183 / 100)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 100*w - 158
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 183 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        100266387*v^2 +
        169719774*u*v +
        70081812*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        31011399983*v^4 +
        106563503532*u*v^3 +
        129180200698*u^2*v^2 +
        64695053232*u^3*v +
        11459721708*u^4) / 1562500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (183 / 100) ≤ w) (hr : w ≤ (52 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 100*w - 183
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 208 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        70081812*v^2 +
        110607474*u*v +
        41154087*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        11459721708*v^4 +
        26982720432*u*v^3 +
        16043202298*u^2*v^2 +
        527755132*u^3*v +
        400317183*u^4) / 1562500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (52 / 25) ≤ w) (hr : w ≤ (233 / 100)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 100*w - 208
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 233 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        41154087*v^2 +
        54008874*u*v +
        13483212*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        400317183*v^4 +
        2674782332*u*v^3 +
        22484283898*u^2*v^2 +
        43667177032*u^3*v +
        23850123908*u^4) / 1562500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (233 / 100) ≤ w) (hr : w ≤ (491 / 200)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 200*w - 466
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 491 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        53932851*v^2 +
        53780802*u*v +
        476376*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        381601982543*v^4 +
        1940274478972*u*v^3 +
        3669545526658*u^2*v^2 +
        3058061046572*u^3*v +
        947580781968*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (491 / 200) ≤ w) (hr : w ≤ (1007 / 400)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 400*w - 982
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1007 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 25137) (by norm_num)
  · calc
      0 < (15625 +
        23813664740201527*v^3 +
        81273581888794881*u*v^2 +
        74796397803901431*u^2*v +
        17590966465011202*u^3) / 250000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (1007 / 400) ≤ w) (hr : w ≤ (129 / 50)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 400*w - 1007
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1032 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        983765086*v^2 +
        4537292222*u*v +
        3537816511*u^2) / 50000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        318422259315136*v^4 +
        1124374680329644*u*v^3 +
        1476682864271866*u^2*v^2 +
        854768103502844*u^3*v +
        184047479386111*u^4) / 10000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (129 / 50) ≤ w) (hr : w ≤ (541 / 200)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 200*w - 516
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 541 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        884454127*v^2 +
        3038078654*u*v +
        2137913902*u^2) / 12500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        11502967461631*v^4 +
        31189596601724*u*v^3 +
        28716842555386*u^2*v^2 +
        10315092777124*u^3*v +
        1294698502456*u^4) / 625000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (541 / 200) ≤ w) (hr : w ≤ (1107 / 400)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 400*w - 1082
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1107 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        8551655611*v^2 +
        19578809522*u*v +
        11011443286*u^2) / 50000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        20715176039311*v^4 +
        41770314018844*u*v^3 +
        23178906775666*u^2*v^2 +
        4862784027044*u^3*v +
        2748834371536*u^4) / 10000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (1107 / 400) ≤ w) (hr : w ≤ (283 / 100)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 400*w - 1107
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1132 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        11011443286*v^2 +
        24466963622*u*v +
        13439809711*u^2) / 50000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        2748834371536*v^4 +
        17127890945244*u*v^3 +
        59974227530266*u^2*v^2 +
        80554604648444*u^3*v +
        34969252832511*u^4) / 10000000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : (283 / 100) ≤ w) (hr : w ≤ (77 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 100*w - 283
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 308 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        839988106*v^2 +
        2283140162*u*v +
        1427441431*u^2) / 3125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        136598643876*v^4 +
        1473307179904*u*v^3 +
        5358200337706*u^2*v^2 +
        7101314086204*u^3*v +
        3089641425151*u^4) / 39062500000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (77 / 25) ≤ w) (hr : w ≤ (102 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 25*w - 77
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 102 - 25*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        178430178*v^2 +
        642731706*u*v +
        432880278*u^2) / 390625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        12068911816*v^4 +
        130420203739*u*v^3 +
        480853804696*u^2*v^2 +
        693151879814*u^3*v +
        340468507666*u^4) / 152587890625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (102 / 25) ≤ w) (hr : w ≤ (127 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 25*w - 102
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 127 - 25*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        432880278*v^2 +
        1088789406*u*v +
        624487878*u^2) / 390625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        340468507666*v^4 +
        2030596181514*u*v^3 +
        4493186709796*u^2*v^2 +
        4370164702589*u^3*v +
        1576924807266*u^4) / 152587890625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (127 / 25) ≤ w) (hr : w ≤ (152 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 25*w - 127
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 152 - 25*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        624487878*v^2 +
        1409162106*u*v +
        753252978*u^2) / 390625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        1576924807266*v^4 +
        8245233755539*u*v^3 +
        16118393868646*u^2*v^2 +
        13961768059114*u^3*v +
        4521502279366*u^4) / 152587890625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (152 / 25) ≤ w) (hr : w ≤ (177 / 25)) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 25*w - 152
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 177 - 25*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 25137) (by norm_num)
  · calc
      0 < (625 +
        753252978*v^2 +
        1603849806*u*v +
        819175578*u^2) / 390625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        4521502279366*v^4 +
        22210250175814*u*v^3 +
        40863840218746*u^2*v^2 +
        33375197949389*u^3*v +
        10209924767716*u^4) / 152587890625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_19 (w : ℝ) (hl : (177 / 25) ≤ w) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  let u : ℝ := 25*w - 177
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 25137) (by norm_num)
  · calc
      0 < (14221555452576947 +
        1110424531259208*u +
        16074431200404*u^2 +
        65148367284*u^3) / 15625 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (2 / 25) ≤ w) :
    Under 0 ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3) ((-1600205) + 767082*w) 25137 ((w - (2 / 25))^2) (w^2) := by
  rcases le_total w ((1007 / 400) : ℝ) with l0 | r0
  · rcases le_total w ((79 / 50) : ℝ) with l1 | r1
    · rcases le_total w ((91 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((33 / 100) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((29 / 50) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · rcases le_total w ((27 / 25) : ℝ) with l4 | r4
          · exact checkstrip_3 w r3 l4
          · exact checkstrip_4 w r4 l1
    · rcases le_total w ((52 / 25) : ℝ) with l2 | r2
      · rcases le_total w ((183 / 100) : ℝ) with l3 | r3
        · exact checkstrip_5 w r1 l3
        · exact checkstrip_6 w r3 l2
      · rcases le_total w ((233 / 100) : ℝ) with l3 | r3
        · exact checkstrip_7 w r2 l3
        · rcases le_total w ((491 / 200) : ℝ) with l4 | r4
          · exact checkstrip_8 w r3 l4
          · exact checkstrip_9 w r4 l0
  · rcases le_total w ((77 / 25) : ℝ) with l1 | r1
    · rcases le_total w ((541 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((129 / 50) : ℝ) with l3 | r3
        · exact checkstrip_10 w r0 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((1107 / 400) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · rcases le_total w ((283 / 100) : ℝ) with l4 | r4
          · exact checkstrip_13 w r3 l4
          · exact checkstrip_14 w r4 l1
    · rcases le_total w ((127 / 25) : ℝ) with l2 | r2
      · rcases le_total w ((102 / 25) : ℝ) with l3 | r3
        · exact checkstrip_15 w r1 l3
        · exact checkstrip_16 w r3 l2
      · rcases le_total w ((152 / 25) : ℝ) with l3 | r3
        · exact checkstrip_17 w r2 l3
        · rcases le_total w ((177 / 25) : ℝ) with l4 | r4
          · exact checkstrip_18 w r3 l4
          · exact checkstrip_19 w r4

theorem certifiedRow : TotalProof (2 / 5) (687023 / 4000000) := by
  refine ⟨-12503, -140270, 1515289, -647933, -1600205, 767082, 25137, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (2 / 5)) (K := 25137)
    (P := fun w => ((-12503) + (-140270)*w + 1515289*w^2 + (-647933)*w^3))
    (B := fun w => ((-1600205) + 767082*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((2 / 5) : ℝ)^2/2 = (2 / 25) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((2 / 5) : ℝ)^2/2 = (2 / 25) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T2_5
end
