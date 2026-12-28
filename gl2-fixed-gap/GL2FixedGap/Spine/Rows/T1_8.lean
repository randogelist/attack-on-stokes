import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T1_8

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        2204006*v +
        775969*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1140284*v^3 +
        2650448*u*v^2 +
        1127770*u^2*v +
        134184*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (5 / 4)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 4*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        3103879*v +
        1675842*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        4293919*v^3 +
        7080013*u*v^2 +
        2873189*u^2*v +
        345384*u^3) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (5 / 4) ≤ w) (hr : w ≤ (21 / 16)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 16*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        6703371*v +
        5275334*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        22104639*v^3 +
        36921325*u*v^2 +
        17007881*u^2*v +
        2449484*u^3) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (21 / 16) ≤ w) (hr : w ≤ (43 / 32)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 32*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 43 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        10550669*v +
        9122632*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        19595879*v^3 +
        20149921*u*v^2 +
        2020235*u^2*v +
        1724482*u^3) / 16384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (43 / 32) ≤ w) (hr : w ≤ (11 / 8)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 32*w - 43
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 44 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        9122632*v +
        7694595*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1724482*v^3 +
        8326657*u*v^2 +
        32762765*u^2*v +
        26418879*u^3) / 16384 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (11 / 8) ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 8*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        1923648*v +
        495611*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        412794*v^3 +
        4144249*u*v^2 +
        12564557*u^2*v +
        9091391*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 2*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        88161499478*v^3 +
        1288288031552*u*v^2 +
        1418550286893*u^2*v +
        406637915963*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 2*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        406637915963*v^3 +
        1021277208885*u*v^2 +
        493741875536*u^2*v +
        67316743758*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ (21 / 8)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 8*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        1077067900143*v^3 +
        2064037123381*u*v^2 +
        1132614235420*u^2*v +
        192698552468*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (21 / 8) ≤ w) (hr : w ≤ (43 / 16)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 16*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 43 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        770794209875*v^3 +
        1203345473593*u*v^2 +
        471212627506*u^2*v +
        62188133931*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (43 / 16) ≤ w) (hr : w ≤ (87 / 32)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 32*w - 86
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 87 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        497505071455*v^3 +
        353922311513*u*v^2 +
        110298649409*u^2*v +
        277408179494*u^3) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : (87 / 32) ≤ w) (hr : w ≤ (11 / 4)) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 32*w - 87
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        277408179494*v^3 +
        1554150427555*u*v^2 +
        3241625867805*u^2*v +
        1988410389887*u^3) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : (11 / 4) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 4*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        15534456170*v^3 +
        216828699876*u*v^2 +
        905118962045*u^2*v +
        797931798911*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : 3 ≤ w) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 182174) (by norm_num)
  · calc
      0 < (49870737432 +
        372169108672*u +
        800386172519*u^2 +
        376428322288*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w ((21 / 16) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((5 / 4) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((11 / 8) : ℝ) with l2 | r2
      · rcases le_total w ((43 / 32) : ℝ) with l3 | r3
        · exact checkcap_3 w r1 l3
        · exact checkcap_4 w r3 l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_5 w r2 l3
        · exact checkcap_6 w r3 l0
  · rcases le_total w ((43 / 16) : ℝ) with l1 | r1
    · rcases le_total w ((5 / 2) : ℝ) with l2 | r2
      · exact checkcap_7 w r0 l2
      · rcases le_total w ((21 / 8) : ℝ) with l3 | r3
        · exact checkcap_8 w r2 l3
        · exact checkcap_9 w r3 l1
    · rcases le_total w ((11 / 4) : ℝ) with l2 | r2
      · rcases le_total w ((87 / 32) : ℝ) with l3 | r3
        · exact checkcap_10 w r1 l3
        · exact checkcap_11 w r3 l2
      · rcases le_total w (3 : ℝ) with l3 | r3
        · exact checkcap_12 w r2 l3
        · exact checkcap_13 w r3

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  let u : ℝ := 128*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1 +
        282112895*v +
        280684858*u) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        147099484159*v^3 +
        434987302909*u*v^2 +
        428628007805*u^2*v +
        140740447344*u^3) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (1 / 128) ≤ w) (hr : w ≤ (33 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1024 +
        280684858*v^2 +
        515672532*u*v +
        237902458*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        140740447344*v^4 +
        357948484640*u*v^3 +
        324605852608*u^2*v^2 +
        123394696416*u^3*v +
        16743065808*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (33 / 128) ≤ w) (hr : w ≤ (49 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 49 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (256 +
        237902458*v^2 +
        455871108*u*v +
        218697346*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        16743065808*v^4 +
        38761046640*u*v^3 +
        29544784624*u^2*v^2 +
        8285116880*u^3*v +
        804949632*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (49 / 128) ≤ w) (hr : w ≤ (53 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 49
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 53 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (16 +
        437394693*v^2 +
        865551178*u*v +
        428247572*u^2) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        804949632*v^4 +
        1953468940*u*v^3 +
        1625654764*u^2*v^2 +
        590278900*u^3*v +
        113325618*u^4) / 268435456 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (53 / 128) ≤ w) (hr : w ≤ (57 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 53
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 57 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (16 +
        428247572*v^2 +
        847439110*u*v +
        419282625*u^2) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        113325618*v^4 +
        316326044*u*v^3 +
        803796196*u^2*v^2 +
        1092223092*u^3*v +
        491609496*u^4) / 268435456 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (57 / 128) ≤ w) (hr : w ≤ (65 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 57
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 65 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (64 +
        209641312*v^2 +
        410408764*u*v +
        200949626*u^2) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        491609496*v^4 +
        3714867768*u*v^3 +
        10102081912*u^2*v^2 +
        10874278952*u^3*v +
        3998370096*u^4) / 4294967296 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (65 / 128) ≤ w) (hr : w ≤ (129 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 65
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 129 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (4096 +
        200949626*v^2 +
        333823156*u*v +
        144532666*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16777216 +
        3998370096*v^4 +
        56947091840*u*v^3 +
        240896855392*u^2*v^2 +
        255234982656*u^3*v +
        79225804272*u^4) / 17592186044416 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (129 / 128) ≤ w) (hr : w ≤ (257 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 129
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 257 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (16384 +
        144532666*v^2 +
        199549684*u*v +
        101653562*u^2) / 2097152 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        79225804272*v^4 +
        440239685952*u*v^3 +
        647551164448*u^2*v^2 +
        99645592640*u^3*v +
        4131594096*u^4) / 281474976710656 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (257 / 128) ≤ w) (hr : w ≤ (265 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 257
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 265 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (64 +
        101653562*v^2 +
        203541964*u*v +
        102070576*u^2) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        4131594096*v^4 +
        11331425368*u*v^3 +
        10663320712*u^2*v^2 +
        3998500552*u^3*v +
        537925896*u^4) / 4294967296 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (265 / 128) ≤ w) (hr : w ≤ (269 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 265
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 269 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (16 +
        204141153*v^2 +
        408881494*u*v +
        204831428*u^2) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        537925896*v^4 +
        1228305100*u*v^3 +
        931203532*u^2*v^2 +
        348122596*u^3*v +
        107480442*u^4) / 268435456 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (269 / 128) ≤ w) (hr : w ≤ (273 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 269
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 273 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (16 +
        204831428*v^2 +
        410444218*u*v +
        205703877*u^2) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        107480442*v^4 +
        511720940*u*v^3 +
        1421998564*u^2*v^2 +
        1758412020*u^3*v +
        740836128*u^4) / 268435456 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (273 / 128) ≤ w) (hr : w ≤ (289 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 273
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 289 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (256 +
        102851938*v^2 +
        207630948*u*v +
        105507706*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        740836128*v^4 +
        7783074480*u*v^3 +
        28372675024*u^2*v^2 +
        37664088080*u^3*v +
        16380287952*u^4) / 68719476736 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (289 / 128) ≤ w) (hr : w ≤ (321 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 289
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 321 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (1024 +
        105507706*v^2 +
        217784340*u*v +
        115191418*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        16380287952*v^4 +
        121235279264*u*v^3 +
        320072664064*u^2*v^2 +
        353889947232*u^3*v +
        139418459184*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (321 / 128) ≤ w) (hr : w ≤ (385 / 128)) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 321
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 385 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (4096 +
        115191418*v^2 +
        255579828*u*v +
        152047546*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16777216 +
        139418459184*v^4 +
        965241615744*u*v^3 +
        2438868402016*u^2*v^2 +
        2658998144768*u^3*v +
        1057891854576*u^4) / 17592186044416 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (385 / 128) ≤ w) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 385
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_left (K := 182174) (by norm_num)
  · calc
      0 < (4865521504 +
        24257632*u +
        91087*u^2) / 4096 := by positivity
      _ = _ := by
        dsimp only [u]
        ring
  · calc
      0 < (135410157385856 +
        3145138547072*u +
        25288284224*u^2 +
        81576256*u^3 +
        91087*u^4) / 134217728 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (1 / 128) ≤ w) :
    Under 0 ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3) ((-2204007) + 1428037*w) 182174 ((w - (1 / 128))^2) (w^2) := by
  rcases le_total w ((257 / 128) : ℝ) with l0 | r0
  · rcases le_total w ((53 / 128) : ℝ) with l1 | r1
    · rcases le_total w ((33 / 128) : ℝ) with l2 | r2
      · exact checkstrip_0 w hl l2
      · rcases le_total w ((49 / 128) : ℝ) with l3 | r3
        · exact checkstrip_1 w r2 l3
        · exact checkstrip_2 w r3 l1
    · rcases le_total w ((65 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((57 / 128) : ℝ) with l3 | r3
        · exact checkstrip_3 w r1 l3
        · exact checkstrip_4 w r3 l2
      · rcases le_total w ((129 / 128) : ℝ) with l3 | r3
        · exact checkstrip_5 w r2 l3
        · exact checkstrip_6 w r3 l0
  · rcases le_total w ((273 / 128) : ℝ) with l1 | r1
    · rcases le_total w ((265 / 128) : ℝ) with l2 | r2
      · exact checkstrip_7 w r0 l2
      · rcases le_total w ((269 / 128) : ℝ) with l3 | r3
        · exact checkstrip_8 w r2 l3
        · exact checkstrip_9 w r3 l1
    · rcases le_total w ((321 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((289 / 128) : ℝ) with l3 | r3
        · exact checkstrip_10 w r1 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((385 / 128) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · exact checkstrip_13 w r3

theorem certifiedRow : TotalProof (1 / 8) (1045246 / 4000000) := by
  refine ⟨-140285, 770404, 752274, -516578, -2204007, 1428037, 182174, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (1 / 8)) (K := 182174)
    (P := fun w => ((-140285) + 770404*w + 752274*w^2 + (-516578)*w^3))
    (B := fun w => ((-2204007) + 1428037*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((1 / 8) : ℝ)^2/2 = (1 / 128) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((1 / 8) : ℝ)^2/2 = (1 / 128) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T1_8
end
