import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T1_6

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        2190475*v +
        782358*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1141779*v^3 +
        2679093*u*v^2 +
        1169050*u^2*v +
        142962*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (5 / 4)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 4*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        3129435*v +
        1721318*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        4574815*v^3 +
        7803133*u*v^2 +
        3421579*u^2*v +
        448874*u^3) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (5 / 4) ≤ w) (hr : w ≤ (21 / 16)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 16*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        6885275*v +
        5477158*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        28727999*v^3 +
        52984685*u*v^2 +
        29011761*u^2*v +
        5010688*u^3) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (21 / 16) ≤ w) (hr : w ≤ (43 / 32)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 32*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 43 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        10954317*v +
        9546200*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        40085511*v^3 +
        64337745*u*v^2 +
        28405411*u^2*v +
        4408790*u^3) / 16384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (43 / 32) ≤ w) (hr : w ≤ (87 / 64)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 64*w - 86
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 87 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        19092401*v +
        17684284*u) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        35270327*v^3 +
        45094817*u*v^2 +
        25885239*u^2*v +
        16316362*u^3) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (87 / 64) ≤ w) (hr : w ≤ (11 / 8)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 64*w - 87
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        17684284*v +
        16276167*u) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        16316362*v^3 +
        72012933*u*v^2 +
        137350205*u^2*v +
        81909247*u^3) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (11 / 8) ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 8*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        2034520*v +
        626403*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        159978*v^3 +
        2173333*u*v^2 +
        9246765*u^2*v +
        7489023*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 2*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        59391108782*v^3 +
        1211735717336*u*v^2 +
        1364521981669*u^2*v +
        395483590127*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 2*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        395483590127*v^3 +
        1008379559093*u*v^2 +
        499450872184*u^2*v +
        69861120230*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ (21 / 8)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 8*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        1117777923695*v^3 +
        2193863725109*u*v^2 +
        1253454854548*u^2*v +
        223195607387*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (21 / 8) ≤ w) (hr : w ≤ (43 / 16)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 16*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 43 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        1785564859103*v^3 +
        3021222447761*u*v^2 +
        1398831994561*u^2*v +
        209000960156*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : (43 / 16) ≤ w) (hr : w ≤ (87 / 32)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 32*w - 86
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 87 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        1672007681255*v^3 +
        1928706587393*u*v^2 +
        542512809235*u^2*v +
        331640457350*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : (87 / 32) ≤ w) (hr : w ≤ (11 / 4)) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 32*w - 87
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        331640457350*v^3 +
        1447329934865*u*v^2 +
        3738340838653*u^2*v +
        2668477915391*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : (11 / 4) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 4*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        10423741856*v^3 +
        164617878928*u*v^2 +
        791985033221*u^2*v +
        729444004655*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_14 (w : ℝ) (hl : 3 ≤ w) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 179281) (by norm_num)
  · calc
      0 < (45590250291 +
        349086745186*u +
        768979826451*u^2 +
        366612434024*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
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

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  let u : ℝ := 72*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1 +
        157714271*v +
        156306154*u) / 72 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        26459550719*v^3 +
        77444387709*u*v^2 +
        75482626497*u^2*v +
        24498045120*u^3) / 186624 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (1 / 72) ≤ w) (hr : w ≤ (19 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 72*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 19 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (324 +
        156306154*v^2 +
        287266202*u*v +
        132573577*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (104976 +
        24498045120*v^4 +
        62199340014*u*v^3 +
        56270850732*u^2*v^2 +
        21320527746*u^3*v +
        2881667757*u^4) / 19591041024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (19 / 72) ≤ w) (hr : w ≤ (7 / 18)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 72*w - 19
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 28 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (81 +
        530294311*v^2 +
        1016350526*u*v +
        487669744*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        46106684127*v^4 +
        106075882764*u*v^3 +
        79984639674*u^2*v^2 +
        21983266044*u^3*v +
        2098520856*u^4) / 19591041024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (7 / 18) ≤ w) (hr : w ≤ (121 / 288)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 288*w - 112
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 121 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (81 +
        7802715919*v^2 +
        15441387686*u*v +
        7640285296*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        537221339391*v^4 +
        1279177669884*u*v^3 +
        1040220440154*u^2*v^2 +
        377143955724*u^3*v +
        79010541912*u^4) / 5015306502144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (121 / 288) ≤ w) (hr : w ≤ (65 / 144)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 288*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 130 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (81 +
        7640285296*v^2 +
        15119753498*u*v +
        7481081731*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        79010541912*v^4 +
        254940379572*u*v^3 +
        673609711698*u^2*v^2 +
        884313963228*u^3*v +
        386764785039*u^4) / 5015306502144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (65 / 144) ≤ w) (hr : w ≤ (37 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 144*w - 65
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 74 - 144*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (81 +
        1870270432*v^2 +
        3661745846*u*v +
        1793088943*u^2) / 93312 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        24172799064*v^4 +
        179534343372*u*v^3 +
        478880368794*u^2*v^2 +
        509047050876*u^3*v +
        185658922239*u^4) / 313456656384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (37 / 72) ≤ w) (hr : w ≤ (73 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 72*w - 37
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 73 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1296 +
        112068058*v^2 +
        186352136*u*v +
        80738194*u^2) / 93312 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1679616 +
        725230164*v^4 +
        10200565596*u*v^3 +
        42673503204*u^2*v^2 +
        45088091364*u^3*v +
        13981057176*u^4) / 313456656384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (73 / 72) ≤ w) (hr : w ≤ (145 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 72*w - 73
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 145 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (5184 +
        80738194*v^2 +
        111724892*u*v +
        56803162*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (26873856 +
        13981057176*v^4 +
        77596503384*u*v^3 +
        114085455768*u^2*v^2 +
        17756793480*u^3*v +
        744921264*u^4) / 5015306502144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (145 / 72) ≤ w) (hr : w ≤ (299 / 144)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 144*w - 290
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 299 - 144*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (81 +
        908850607*v^2 +
        1819582646*u*v +
        912345568*u^2) / 93312 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        190699843839*v^4 +
        526365640572*u*v^3 +
        500182461594*u^2*v^2 +
        190335108876*u^3*v +
        25949139864*u^4) / 313456656384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (299 / 144) ≤ w) (hr : w ≤ (607 / 288)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 288*w - 598
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 607 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (81 +
        3649382275*v^2 +
        7308981530*u*v +
        3661212784*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        415186237839*v^4 +
        968436555996*u*v^3 +
        753680137554*u^2*v^2 +
        276376589364*u^3*v +
        76077465816*u^4) / 5015306502144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (607 / 288) ≤ w) (hr : w ≤ (77 / 36)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 288*w - 607
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 616 - 288*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (81 +
        3661212784*v^2 +
        7335869606*u*v +
        3676270351*u^2) / 373248 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        76077465816*v^4 +
        332243137164*u*v^3 +
        921279780954*u^2*v^2 +
        1164243827964*u^3*v +
        499260414207*u^4) / 5015306502144 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (77 / 36) ≤ w) (hr : w ≤ (163 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 72*w - 154
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 163 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (81 +
        229766896*v^2 +
        463701566*u*v +
        235548199*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (6561 +
        1950235992*v^4 +
        20813410044*u*v^3 +
        77245738074*u^2*v^2 +
        103508839404*u^3*v +
        45256971231*u^4) / 19591041024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (163 / 72) ≤ w) (hr : w ≤ (181 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 72*w - 163
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 181 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (324 +
        58887049*v^2 +
        121471514*u*v +
        64197994*u^2) / 23328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (104976 +
        2828560701*v^4 +
        21004123494*u*v^3 +
        55606268088*u^2*v^2 +
        61604124906*u^3*v +
        24304115460*u^4) / 19591041024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (181 / 72) ≤ w) (hr : w ≤ (217 / 72)) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 72*w - 181
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 217 - 72*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (1296 +
        64197994*v^2 +
        142244936*u*v +
        84501058*u^2) / 93312 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1679616 +
        24304115460*v^4 +
        168441135708*u*v^3 +
        425973058884*u^2*v^2 +
        464739170916*u^3*v +
        184994265864*u^4) / 313456656384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (217 / 72) ≤ w) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  let u : ℝ := 72*w - 217
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_left (K := 179281) (by norm_num)
  · calc
      0 < (3042038124 +
        26757180*u +
        179281*u^2) / 2592 := by positivity
      _ = _ := by
        dsimp only [u]
        ring
  · calc
      0 < (26639174284560 +
        1100951570160*u +
        15746793480*u^2 +
        90322632*u^3 +
        179281*u^4) / 26873856 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (1 / 72) ≤ w) :
    Under 0 ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3) ((-2190476) + 1408117*w) 179281 ((w - (1 / 72))^2) (w^2) := by
  rcases le_total w ((145 / 72) : ℝ) with l0 | r0
  · rcases le_total w ((121 / 288) : ℝ) with l1 | r1
    · rcases le_total w ((19 / 72) : ℝ) with l2 | r2
      · exact checkstrip_0 w hl l2
      · rcases le_total w ((7 / 18) : ℝ) with l3 | r3
        · exact checkstrip_1 w r2 l3
        · exact checkstrip_2 w r3 l1
    · rcases le_total w ((37 / 72) : ℝ) with l2 | r2
      · rcases le_total w ((65 / 144) : ℝ) with l3 | r3
        · exact checkstrip_3 w r1 l3
        · exact checkstrip_4 w r3 l2
      · rcases le_total w ((73 / 72) : ℝ) with l3 | r3
        · exact checkstrip_5 w r2 l3
        · exact checkstrip_6 w r3 l0
  · rcases le_total w ((77 / 36) : ℝ) with l1 | r1
    · rcases le_total w ((299 / 144) : ℝ) with l2 | r2
      · exact checkstrip_7 w r0 l2
      · rcases le_total w ((607 / 288) : ℝ) with l3 | r3
        · exact checkstrip_8 w r2 l3
        · exact checkstrip_9 w r3 l1
    · rcases le_total w ((181 / 72) : ℝ) with l2 | r2
      · rcases le_total w ((163 / 72) : ℝ) with l3 | r3
        · exact checkstrip_10 w r1 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((217 / 72) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · exact checkstrip_13 w r3

theorem certifiedRow : TotalProof (1 / 6) (1011700 / 4000000) := by
  refine ⟨-141780, 746244, 763799, -511226, -2190476, 1408117, 179281, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (1 / 6)) (K := 179281)
    (P := fun w => ((-141780) + 746244*w + 763799*w^2 + (-511226)*w^3))
    (B := fun w => ((-2190476) + 1408117*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((1 / 6) : ℝ)^2/2 = (1 / 72) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((1 / 6) : ℝ)^2/2 = (1 / 72) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T1_6
end
