import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T1_10

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        2209902*v +
        772875*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1139220*v^3 +
        2637192*u*v^2 +
        1109147*u^2*v +
        130306*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (5 / 4)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 4*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        3091503*v +
        1654476*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        8339647*v^3 +
        13527277*u*v^2 +
        5274877*u^2*v +
        606378*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (5 / 4) ≤ w) (hr : w ≤ (21 / 16)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 16*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        6617907*v +
        5180880*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        38808255*v^3 +
        61132877*u*v^2 +
        25027617*u^2*v +
        3222126*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (21 / 16) ≤ w) (hr : w ≤ (85 / 64)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 64*w - 84
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 85 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        20723523*v +
        19286496*u) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        206216127*v^3 +
        372868557*u*v^2 +
        210064817*u^2*v +
        43931518*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (85 / 64) ≤ w) (hr : w ≤ (43 / 32)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 64*w - 85
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 86 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        19286496*v +
        17849469*u) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        43931518*v^3 +
        53524291*u*v^2 +
        59787505*u^2*v +
        50713863*u^3) / 262144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (43 / 32) ≤ w) (hr : w ≤ (11 / 8)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 32*w - 43
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 44 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        8924734*v +
        7487707*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        6339232*v^3 +
        42106217*u*v^2 +
        108240173*u^2*v +
        72992319*u^3) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (11 / 8) ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 8*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        1871926*v +
        434899*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1140504*v^3 +
        10342561*u*v^2 +
        28414317*u^2*v +
        19731391*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 2*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        101320525920*v^3 +
        1322421418572*u*v^2 +
        1441745649205*u^2*v +
        411156489195*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 2*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        411156489195*v^3 +
        1025193285965*u*v^2 +
        489316692092*u^2*v +
        65791627964*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ (21 / 8)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 8*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        2105332094879*v^3 +
        3980461819037*u*v^2 +
        2132796924783*u^2*v +
        352923066946*u^3) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (21 / 8) ≤ w) (hr : w ≤ (43 / 16)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 16*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 43 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        2823384535575*v^3 +
        4174042710945*u*v^2 +
        1425206155783*u^2*v +
        169803846734*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : (43 / 16) ≤ w) (hr : w ≤ (87 / 32)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 32*w - 86
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 87 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        1358430773879*v^3 +
        412113859313*u*v^2 +
        415019276151*u^2*v +
        1456592057038*u^3) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : (87 / 32) ≤ w) (hr : w ≤ (11 / 4)) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 32*w - 87
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        1456592057038*v^3 +
        8324533066077*u*v^2 +
        16231141439165*u^2*v +
        9458456296447*u^3) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : (11 / 4) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 4*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        18473547453*v^3 +
        245174196268*u*v^2 +
        964630134813*u^2*v +
        833185352319*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_14 (w : ℝ) (hl : 3 ≤ w) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 183491) (by norm_num)
  · calc
      0 < (52074084520 +
        383731480536*u +
        815469983599*u^2 +
        381023465284*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  rcases le_total w ((3 / 2) : ℝ) with l0 | r0
  · rcases le_total w ((21 / 16) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((5 / 4) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((43 / 32) : ℝ) with l2 | r2
      · rcases le_total w ((85 / 64) : ℝ) with l3 | r3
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

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  let u : ℝ := 200*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (1 +
        441980599*v +
        440543572*u) / 200 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1113767999999*v^3 +
        3310085279997*u*v^2 +
        3278717044597*u^2*v +
        1082400283730*u^3) / 8000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (1 / 200) ≤ w) (hr : w ≤ (51 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 51 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (2500 +
        440543572*v^2 +
        809235794*u*v +
        373279497*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        1082400283730*v^4 +
        2753791464570*u*v^3 +
        2498436606330*u^2*v^2 +
        950362953870*u^3*v +
        129051622130*u^4) / 50000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (51 / 200) ≤ w) (hr : w ≤ (19 / 50)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 51
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 76 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (625 +
        1493117991*v^2 +
        2860882382*u*v +
        1372351666*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        1032412977047*v^4 +
        2393026046788*u*v^3 +
        1827915233082*u^2*v^2 +
        514603608988*u^3*v +
        50168492522*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (19 / 50) ≤ w) (hr : w ≤ (329 / 800)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 800*w - 304
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 329 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (625 +
        21957626671*v^2 +
        43450537142*u*v +
        21497497746*u^2) / 8000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        12843134085887*v^4 +
        31281039453948*u*v^3 +
        26146159626522*u^2*v^2 +
        9500407484748*u^3*v +
        1795020273162*u^4) / 6400000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (329 / 800) ≤ w) (hr : w ≤ (177 / 400)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 800*w - 329
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 354 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (625 +
        21497497746*v^2 +
        42539453842*u*v +
        21046543371*u^2) / 8000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        1795020273162*v^4 +
        4859754700548*u*v^3 +
        12224201273922*u^2*v^2 +
        16739357976348*u^3*v +
        7582758176687*u^4) / 6400000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (177 / 400) ≤ w) (hr : w ≤ (101 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 400*w - 177
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 202 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (625 +
        5261635842*v^2 +
        10300088134*u*v +
        5043039567*u^2) / 2000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        473922386042*v^4 +
        3594648885468*u*v^3 +
        9816081441402*u^2*v^2 +
        10594709083068*u^3*v +
        3902221187967*u^4) / 400000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (101 / 200) ≤ w) (hr : w ≤ (201 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 101
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 201 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (10000 +
        315189972*v^2 +
        523375444*u*v +
        226534572*u^2) / 2000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (100000000 +
        30486103030*v^4 +
        435330391420*u*v^3 +
        1845715216080*u^2*v^2 +
        1956469670020*u^3*v +
        607344242330*u^4) / 800000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (201 / 200) ≤ w) (hr : w ≤ (401 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 201
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 401 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (40000 +
        226534572*v^2 +
        312456544*u*v +
        159318372*u^2) / 8000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1600000000 +
        607344242330*v^4 +
        3375191567920*u*v^3 +
        4962995889780*u^2*v^2 +
        758338045120*u^3*v +
        31117480930*u^4) / 12800000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (401 / 200) ≤ w) (hr : w ≤ (827 / 400)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 400*w - 802
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 827 - 400*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (625 +
        2549093967*v^2 +
        5104368134*u*v +
        2559861442*u^2) / 2000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        3983037559167*v^4 +
        10861205265468*u*v^3 +
        10122733761402*u^2*v^2 +
        3731509963068*u^3*v +
        489810954842*u^4) / 400000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (827 / 400) ≤ w) (hr : w ≤ (1679 / 800)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 800*w - 1654
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1679 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (625 +
        10239445771*v^2 +
        20509601042*u*v +
        10274742546*u^2) / 8000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        7836975277487*v^4 +
        17169771960348*u*v^3 +
        11955742621122*u^2*v^2 +
        4048022846148*u^3*v +
        1427943954762*u^4) / 6400000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (1679 / 800) ≤ w) (hr : w ≤ (213 / 100)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 800*w - 1679
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1704 - 800*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (625 +
        10274742546*v^2 +
        20589369142*u*v +
        10319213871*u^2) / 8000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        1427943954762*v^4 +
        7375528791948*u*v^3 +
        21938260458522*u^2*v^2 +
        27771130922748*u^3*v +
        11783322348287*u^4) / 6400000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (213 / 100) ≤ w) (hr : w ≤ (451 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 426
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 451 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (625 +
        644950866*v^2 +
        1302166382*u*v +
        661802791*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (390625 +
        46028602922*v^4 +
        486648137788*u*v^3 +
        1766572907082*u^2*v^2 +
        2337537999988*u^3*v +
        1014451674647*u^4) / 25000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (451 / 200) ≤ w) (hr : w ≤ (501 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 451
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 501 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (2500 +
        165450697*v^2 +
        341620994*u*v +
        180757572*u^2) / 500000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6250000 +
        126806459330*v^4 +
        937293011970*u*v^3 +
        2471374757430*u^2*v^2 +
        2729786691270*u^3*v +
        1074632580230*u^4) / 50000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (501 / 200) ≤ w) (hr : w ≤ (601 / 200)) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 501
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 601 - 200*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (10000 +
        180757572*v^2 +
        401303444*u*v +
        238894972*u^2) / 2000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (100000000 +
        1074632580230*v^4 +
        7436017580220*u*v^3 +
        18779497919280*u^2*v^2 +
        20466487418820*u^3*v +
        8140119999530*u^4) / 800000000000000 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (601 / 200) ≤ w) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  let u : ℝ := 200*w - 601
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_left (K := 183491) (by norm_num)
  · calc
      0 < (23889497300 +
        76486500*u +
        183491*u^2) / 20000 := by positivity
      _ = _ := by
        dsimp only [u]
        ring
  · calc
      0 < (1628023999906200 +
        24187985158600*u +
        124415113200*u^2 +
        256799200*u^3 +
        183491*u^4) / 1600000000 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (1 / 200) ≤ w) :
    Under 0 ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3) ((-2209903) + 1437027*w) 183491 ((w - (1 / 200))^2) (w^2) := by
  rcases le_total w ((401 / 200) : ℝ) with l0 | r0
  · rcases le_total w ((329 / 800) : ℝ) with l1 | r1
    · rcases le_total w ((51 / 200) : ℝ) with l2 | r2
      · exact checkstrip_0 w hl l2
      · rcases le_total w ((19 / 50) : ℝ) with l3 | r3
        · exact checkstrip_1 w r2 l3
        · exact checkstrip_2 w r3 l1
    · rcases le_total w ((101 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((177 / 400) : ℝ) with l3 | r3
        · exact checkstrip_3 w r1 l3
        · exact checkstrip_4 w r3 l2
      · rcases le_total w ((201 / 200) : ℝ) with l3 | r3
        · exact checkstrip_5 w r2 l3
        · exact checkstrip_6 w r3 l0
  · rcases le_total w ((213 / 100) : ℝ) with l1 | r1
    · rcases le_total w ((827 / 400) : ℝ) with l2 | r2
      · exact checkstrip_7 w r0 l2
      · rcases le_total w ((1679 / 800) : ℝ) with l3 | r3
        · exact checkstrip_8 w r2 l3
        · exact checkstrip_9 w r3 l1
    · rcases le_total w ((501 / 200) : ℝ) with l2 | r2
      · rcases le_total w ((451 / 200) : ℝ) with l3 | r3
        · exact checkstrip_10 w r1 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((601 / 200) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · exact checkstrip_13 w r3

theorem certifiedRow : TotalProof (1 / 10) (1060757 / 4000000) := by
  refine ⟨-139221, 780468, 747577, -519131, -2209903, 1437027, 183491, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (1 / 10)) (K := 183491)
    (P := fun w => ((-139221) + 780468*w + 747577*w^2 + (-519131)*w^3))
    (B := fun w => ((-2209903) + 1437027*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((1 / 10) : ℝ)^2/2 = (1 / 200) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((1 / 10) : ℝ)^2/2 = (1 / 200) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T1_10
end
