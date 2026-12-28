import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T1_5

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        2175598*v +
        788252*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1143016*v^3 +
        2707558*u*v^2 +
        1211122*u^2*v +
        152159*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (5 / 4)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 4*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        1576505*v +
        882832*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        9738239*v^3 +
        17140397*u*v^2 +
        8033241*u^2*v +
        1136662*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (5 / 4) ≤ w) (hr : w ≤ (21 / 16)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 16*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        3531331*v +
        2837658*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        72746431*v^3 +
        144267213*u*v^2 +
        88230737*u^2*v +
        17215534*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (21 / 16) ≤ w) (hr : w ≤ (43 / 32)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 32*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 43 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        5675317*v +
        4981644*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        137724279*v^3 +
        266836297*u*v^2 +
        159404439*u^2*v +
        30798000*u^3) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (43 / 32) ≤ w) (hr : w ≤ (87 / 64)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 64*w - 86
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 87 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        9963289*v +
        9269616*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        246384007*v^3 +
        471110265*u*v^2 +
        283911347*u^2*v +
        59690668*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (87 / 64) ≤ w) (hr : w ≤ (11 / 8)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 64*w - 87
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        9269616*v +
        8575943*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        59690668*v^3 +
        74232661*u*v^2 +
        51752893*u^2*v +
        37716479*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (11 / 8) ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 8*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        1071992*v +
        378319*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        73664*v^3 +
        1180313*u*v^2 +
        12624173*u^2*v +
        12023103*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 2*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        7613819305*v^3 +
        283218827461*u*v^2 +
        326880084652*u^2*v +
        95839843030*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 2*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        95839843030*v^3 +
        248158973528*u*v^2 +
        125776605213*u^2*v +
        18022241249*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ (21 / 8)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 8*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        576711719999*v^3 +
        1156456108269*u*v^2 +
        684122030239*u^2*v +
        126660025236*u^3) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (21 / 8) ≤ w) (hr : w ≤ (43 / 16)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 16*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 43 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        1013280201895*v^3 +
        1823272787561*u*v^2 +
        943089216435*u^2*v +
        155379014036*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : (43 / 16) ≤ w) (hr : w ≤ (87 / 32)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 32*w - 86
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 87 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        1243032112295*v^3 +
        1821287639577*u*v^2 +
        719941735867*u^2*v +
        163968591852*u^3) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : (87 / 32) ≤ w) (hr : w ≤ (11 / 4)) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 32*w - 87
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        163968591852*v^3 +
        263869815245*u*v^2 +
        909143798333*u^2*v +
        831524958207*u^3) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : (11 / 4) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 4*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        1624072183*v^3 +
        29644577116*u*v^2 +
        171936574333*u^2*v +
        166198452667*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_14 (w : ℝ) (hl : 3 ≤ w) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 176292) (by norm_num)
  · calc
      0 < (41549613167 +
        326658783668*u +
        737467145804*u^2 +
        356518132272*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  rcases le_total w ((3 / 2) : ℝ) with l0 | r0
  · rcases le_total w ((21 / 16) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((5 / 4) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((87 / 64) : ℝ) with l2 | r2
      · rcases le_total w ((43 / 32) : ℝ) with l3 | r3
        · exact checkcap_3 w r1 l3
        · exact checkcap_4 w r3 l2
      · rcases le_total w ((11 / 8) : ℝ) with l3 | r3
        · exact checkcap_5 w r2 l3
        · exact checkcap_6 w r3 l0
  · rcases le_total w ((43 / 16) : ℝ) with l1 | r1
    · rcases le_total w ((5 / 2) : ℝ) with l2 | r2
      · rcases le_total w (2 : ℝ) with l3 | r3
        · exact checkcap_7 w r0 l3
        · exact checkcap_8 w r3 l2
      · rcases le_total w ((21 / 8) : ℝ) with l3 | r3
        · exact checkcap_9 w r2 l3
        · exact checkcap_10 w r3 l1
    · rcases le_total w ((11 / 4) : ℝ) with l2 | r2
      · rcases le_total w ((87 / 32) : ℝ) with l3 | r3
        · exact checkcap_11 w r1 l3
        · exact checkcap_12 w r3 l2
      · rcases le_total w (3 : ℝ) with l3 | r3
        · exact checkcap_13 w r2 l3
        · exact checkcap_14 w r3

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 50)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  let u : ℝ := 50*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (1 +
        54389974*v +
        53696301*u) / 25 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        17877124999*v^3 +
        51827649997*u*v^2 +
        49985177697*u^2*v +
        16035158278*u^3) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 50)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (1 / 50) ≤ w) (hr : w ≤ (27 / 100)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 100*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 27 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        107392603*v^2 +
        197443381*u*v +
        91152603*u^2) / 31250 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        128281266231*v^4 +
        325154778624*u*v^3 +
        293479289736*u^2*v^2 +
        110841699149*u^3*v +
        14924562431*u^4) / 390625000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (27 / 100) ≤ w) (hr : w ≤ (79 / 200)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 54
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 79 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        364610415*v^2 +
        698944480*u*v +
        335435890*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        238792998911*v^4 +
        546024400244*u*v^3 +
        407321474766*u^2*v^2 +
        109695650694*u^3*v +
        10294217886*u^4) / 6250000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (79 / 200) ≤ w) (hr : w ≤ (341 / 800)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 800*w - 316
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 341 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        5366974255*v^2 +
        10621657710*u*v +
        5255785280*u^2) / 2000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        2635319779071*v^4 +
        6156077250684*u*v^3 +
        4896310357626*u^2*v^2 +
        1788501954484*u^3*v +
        413637709096*u^4) / 1600000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (341 / 800) ≤ w) (hr : w ≤ (183 / 400)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 800*w - 341
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 366 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        5255785280*v^2 +
        10401483410*u*v +
        5146799955*u^2) / 2000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        413637709096*v^4 +
        1520599718284*u*v^3 +
        4092603649026*u^2*v^2 +
        5203547417084*u^3*v +
        2218594417871*u^4) / 1600000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (183 / 400) ≤ w) (hr : w ≤ (13 / 25)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 400*w - 183
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 208 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        1286699988*v^2 +
        2519458226*u*v +
        1233860063*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        138662151116*v^4 +
        1013502386264*u*v^3 +
        2656916228346*u^2*v^2 +
        2792145402364*u^3*v +
        1010758049791*u^4) / 100000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (13 / 25) ≤ w) (hr : w ≤ (51 / 50)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 26
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 51 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        38558126*v^2 +
        64181727*u*v +
        27827251*u^2) / 15625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        493534203*v^4 +
        6860413362*u*v^3 +
        28402169868*u^2*v^2 +
        29928752087*u^3*v +
        9270742628*u^4) / 48828125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (51 / 50) ≤ w) (hr : w ≤ (101 / 50)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 51
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 101 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (2500 +
        13913625*v^2 +
        19300025*u*v +
        9793700*u^2) / 31250 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        9270742628*v^4 +
        51391407362*u*v^3 +
        75511243818*u^2*v^2 +
        11856361062*u^3*v +
        502281978*u^4) / 781250000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (101 / 50) ≤ w) (hr : w ≤ (833 / 400)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 400*w - 808
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 833 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        626796863*v^2 +
        1254743226*u*v +
        629048188*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        1028673492991*v^4 +
        2854248128764*u*v^3 +
        2734350248346*u^2*v^2 +
        1053685644864*u^3*v +
        145598672916*u^4) / 100000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (833 / 400) ≤ w) (hr : w ≤ (1691 / 800)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 800*w - 1666
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1691 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        2516192755*v^2 +
        5039091810*u*v +
        2524000880*u^2) / 2000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        2329578766671*v^4 +
        5547987441084*u*v^3 +
        4454031128226*u^2*v^2 +
        1653995249884*u^3*v +
        419061436696*u^4) / 1600000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (1691 / 800) ≤ w) (hr : w ≤ (429 / 200)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 800*w - 1691
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1716 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        2524000880*v^2 +
        5056911710*u*v +
        2534012655*u^2) / 2000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        419061436696*v^4 +
        1698496243684*u*v^3 +
        4587534109626*u^2*v^2 +
        5830160047484*u^3*v +
        2522749385471*u^4) / 1600000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (429 / 200) ≤ w) (hr : w ≤ (227 / 100)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 200*w - 429
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 454 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        158375790*v^2 +
        319529980*u*v +
        162256015*u^2) / 125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        9854489786*v^4 +
        105993544994*u*v^3 +
        398450588766*u^2*v^2 +
        537610845444*u^3*v +
        235987952511*u^4) / 6250000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (227 / 100) ≤ w) (hr : w ≤ (63 / 25)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 100*w - 227
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 252 - 100*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        40564003*v^2 +
        83619031*u*v +
        44156853*u^2) / 31250 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        14749247031*v^4 +
        109789608699*u*v^3 +
        291259785786*u^2*v^2 +
        323161186724*u^3*v +
        127630403231*u^4) / 390625000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (63 / 25) ≤ w) (hr : w ≤ (151 / 50)) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 126
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 151 - 50*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (625 +
        22078426*v^2 +
        48851527*u*v +
        28976751*u^2) / 15625 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        15953800403*v^4 +
        110655308162*u*v^3 +
        280022444568*u^2*v^2 +
        305662181887*u^3*v +
        121718526328*u^4) / 48828125000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (151 / 50) ≤ w) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  let u : ℝ := 50*w - 151
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_left (K := 176292) (by norm_num)
  · calc
      0 < (724418800 +
        9101975*u +
        88146*u^2) / 625 := by positivity
      _ = _ := by
        dsimp only [u]
        ring
  · calc
      0 < (3042963158225 +
        181211923425*u +
        3733882275*u^2 +
        30843425*u^3 +
        88146*u^4) / 3125000 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (1 / 50) ≤ w) :
    Under 0 ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3) ((-2175599) + 1387346*w) 176292 ((w - (1 / 50))^2) (w^2) := by
  rcases le_total w ((101 / 50) : ℝ) with l0 | r0
  · rcases le_total w ((341 / 800) : ℝ) with l1 | r1
    · rcases le_total w ((27 / 100) : ℝ) with l2 | r2
      · exact checkstrip_0 w hl l2
      · rcases le_total w ((79 / 200) : ℝ) with l3 | r3
        · exact checkstrip_1 w r2 l3
        · exact checkstrip_2 w r3 l1
    · rcases le_total w ((13 / 25) : ℝ) with l2 | r2
      · rcases le_total w ((183 / 400) : ℝ) with l3 | r3
        · exact checkstrip_3 w r1 l3
        · exact checkstrip_4 w r3 l2
      · rcases le_total w ((51 / 50) : ℝ) with l3 | r3
        · exact checkstrip_5 w r2 l3
        · exact checkstrip_6 w r3 l0
  · rcases le_total w ((429 / 200) : ℝ) with l1 | r1
    · rcases le_total w ((833 / 400) : ℝ) with l2 | r2
      · exact checkstrip_7 w r0 l2
      · rcases le_total w ((1691 / 800) : ℝ) with l3 | r3
        · exact checkstrip_8 w r2 l3
        · exact checkstrip_9 w r3 l1
    · rcases le_total w ((63 / 25) : ℝ) with l2 | r2
      · rcases le_total w ((227 / 100) : ℝ) with l3 | r3
        · exact checkstrip_10 w r1 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((151 / 50) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · exact checkstrip_13 w r3

theorem certifiedRow : TotalProof (1 / 5) (977899 / 4000000) := by
  refine ⟨-143017, 721490, 774946, -505579, -2175599, 1387346, 176292, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (1 / 5)) (K := 176292)
    (P := fun w => ((-143017) + 721490*w + 774946*w^2 + (-505579)*w^3))
    (B := fun w => ((-2175599) + 1387346*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((1 / 5) : ℝ)^2/2 = (1 / 50) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((1 / 5) : ℝ)^2/2 = (1 / 50) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T1_5
end
