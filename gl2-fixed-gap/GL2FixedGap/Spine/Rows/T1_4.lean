import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T1_4

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        2142482*v +
        797553*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1144212*v^3 +
        2759311*u*v^2 +
        1291841*u^2*v +
        170574*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (5 / 4)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 4*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        3190215*v +
        1845286*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2729199*v^3 +
        5067121*u*v^2 +
        2633996*u^2*v +
        419532*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (5 / 4) ≤ w) (hr : w ≤ (11 / 8)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 8*w - 10
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        3690573*v +
        2345644*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1678131*v^3 +
        2283593*u*v^2 +
        590518*u^2*v +
        46785*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (11 / 8) ≤ w) (hr : w ≤ (89 / 64)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 64*w - 88
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 89 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        18765159*v +
        17420230*u) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        23954431*v^3 +
        43052861*u*v^2 +
        24185725*u^2*v +
        5149024*u^3) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (89 / 64) ≤ w) (hr : w ≤ (45 / 32)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 64*w - 89
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 90 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        17420230*v +
        16075301*u) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        5149024*v^3 +
        6708419*u*v^2 +
        8098249*u^2*v +
        6600583*u^3) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (45 / 32) ≤ w) (hr : w ≤ (23 / 16)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 32*w - 45
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 46 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        8037650*v +
        6692721*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        825072*v^3 +
        5401091*u*v^2 +
        13483801*u^2*v +
        8969511*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : (23 / 16) ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 16*w - 23
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 24 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        3346360*v +
        2001431*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1121188*v^3 +
        6719747*u*v^2 +
        12746941*u^2*v +
        7210111*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (25 / 16)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 16*w - 24
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 25 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        2001431*v +
        656502*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        7210111*v^3 +
        30513725*u*v^2 +
        42253315*u^2*v +
        19011430*u^3) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : (25 / 16) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 16*w - 25
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 26 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        6040152717632*v^3 +
        24917535831920*u*v^2 +
        30941012204973*u^2*v +
        12084640531163*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 8*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 14 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        3021160132790*v^3 +
        11719935092628*u*v^2 +
        13665822802349*u^2*v +
        5009070723467*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        1252267680866*v^3 +
        4437497726624*u*v^2 +
        4533694068981*u^2*v +
        1432509785135*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (5 / 2)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 2*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        358127446283*v^3 +
        956299982061*u*v^2 +
        505856569340*u^2*v +
        75775557386*u^3) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_12 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ (21 / 8)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 8*w - 20
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        1212408918191*v^3 +
        2523107165845*u*v^2 +
        1580901092656*u^2*v +
        312225725958*u^3) / 64 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_13 (w : ℝ) (hl : (21 / 8) ≤ w) (hr : w ≤ (43 / 16)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 16*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 43 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        1248902903835*v^3 +
        2458260881941*u*v^2 +
        1467795210784*u^2*v +
        279448673156*u^3) / 256 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_14 (w : ℝ) (hl : (43 / 16) ≤ w) (hr : w ≤ (87 / 32)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 32*w - 86
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 87 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        1117794692627*v^3 +
        2094485695249*u*v^2 +
        1196603792458*u^2*v +
        230418510075*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_15 (w : ℝ) (hl : (87 / 32) ≤ w) (hr : w ≤ (11 / 4)) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 32*w - 87
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        230418510075*v^3 +
        185907267992*u*v^2 +
        73092646317*u^2*v +
        128109608639*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_16 (w : ℝ) (hl : (11 / 4) ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 4*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 12 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        2001712634*v^3 +
        44909660352*u*v^2 +
        507864984077*u^2*v +
        549002798271*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_17 (w : ℝ) (hl : 3 ≤ w) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 170191) (by norm_num)
  · calc
      0 < (34312674892 +
        284785852684*u +
        676188087011*u^2 +
        336183047648*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  rcases le_total w ((13 / 8) : ℝ) with l0 | r0
  · rcases le_total w ((89 / 64) : ℝ) with l1 | r1
    · rcases le_total w ((5 / 4) : ℝ) with l2 | r2
      · rcases le_total w (1 : ℝ) with l3 | r3
        · exact checkcap_0 w hl l3
        · exact checkcap_1 w r3 l2
      · rcases le_total w ((11 / 8) : ℝ) with l3 | r3
        · exact checkcap_2 w r2 l3
        · exact checkcap_3 w r3 l1
    · rcases le_total w ((23 / 16) : ℝ) with l2 | r2
      · rcases le_total w ((45 / 32) : ℝ) with l3 | r3
        · exact checkcap_4 w r1 l3
        · exact checkcap_5 w r3 l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_6 w r2 l3
        · rcases le_total w ((25 / 16) : ℝ) with l4 | r4
          · exact checkcap_7 w r3 l4
          · exact checkcap_8 w r4 l0
  · rcases le_total w ((21 / 8) : ℝ) with l1 | r1
    · rcases le_total w (2 : ℝ) with l2 | r2
      · rcases le_total w ((7 / 4) : ℝ) with l3 | r3
        · exact checkcap_9 w r0 l3
        · exact checkcap_10 w r3 l2
      · rcases le_total w ((5 / 2) : ℝ) with l3 | r3
        · exact checkcap_11 w r2 l3
        · exact checkcap_12 w r3 l1
    · rcases le_total w ((87 / 32) : ℝ) with l2 | r2
      · rcases le_total w ((43 / 16) : ℝ) with l3 | r3
        · exact checkcap_13 w r1 l3
        · exact checkcap_14 w r3 l2
      · rcases le_total w ((11 / 4) : ℝ) with l3 | r3
        · exact checkcap_15 w r2 l3
        · rcases le_total w (3 : ℝ) with l4 | r4
          · exact checkcap_16 w r3 l4
          · exact checkcap_17 w r4

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  let u : ℝ := 32*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        68559455*v +
        67214526*u) / 32 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        590696447*v^3 +
        1685903741*u*v^2 +
        1596541561*u^2*v +
        501395996*u^3) / 4096 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (1 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (1 / 32) ≤ w) (hr : w ≤ (9 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (64 +
        67214526*v^2 +
        123669620*u*v +
        57135858*u^2) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        501395996*v^4 +
        1266755400*u*v^3 +
        1138157288*u^2*v^2 +
        427162152*u^3*v +
        57087324*u^4) / 16777216 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (9 / 32) ≤ w) (hr : w ≤ (13 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (16 +
        57135858*v^2 +
        109572764*u*v +
        52607097*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        57087324*v^4 +
        128942868*u*v^3 +
        94103354*u^2*v^2 +
        24280152*u^3*v +
        2202533*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (13 / 32) ≤ w) (hr : w ≤ (7 / 16)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 14 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        841713567*v^2 +
        1665992854*u*v +
        824449478*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        563848703*v^4 +
        1265313532*u*v^3 +
        964497914*u^2*v^2 +
        369384108*u^3*v +
        106521214*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (7 / 16) ≤ w) (hr : w ≤ (15 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 14
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 15 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        824449478*v^2 +
        1631805058*u*v +
        807525771*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        106521214*v^4 +
        482785604*u*v^3 +
        1304702402*u^2*v^2 +
        1568747676*u^3*v +
        640479855*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (15 / 32) ≤ w) (hr : w ≤ (17 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 15
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 17 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (4 +
        201881442*v^2 +
        395386126*u*v +
        193674875*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16 +
        40029990*v^4 +
        284266428*u*v^3 +
        722953970*u^2*v^2 +
        744376412*u^3*v +
        265829071*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (17 / 32) ≤ w) (hr : w ≤ (33 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (256 +
        48418718*v^2 +
        80764684*u*v +
        35069022*u^2) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        16614316*v^4 +
        225927200*u*v^3 +
        917292344*u^2*v^2 +
        961774272*u^3*v +
        297363708*u^4) / 268435456 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (33 / 32) ≤ w) (hr : w ≤ (65 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 65 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1024 +
        35069022*v^2 +
        48884764*u*v +
        24707966*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        297363708*v^4 +
        1644815952*u*v^3 +
        2414872712*u^2*v^2 +
        387068432*u^3*v +
        16750300*u^4) / 4294967296 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (65 / 32) ≤ w) (hr : w ≤ (67 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 65
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 67 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (4 +
        98831867*v^2 +
        197796526*u*v +
        99134850*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16 +
        268004815*v^4 +
        751952028*u*v^3 +
        732462770*u^2*v^2 +
        289255612*u^3*v +
        40910246*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (67 / 32) ≤ w) (hr : w ≤ (17 / 8)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 67
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 68 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        396539403*v^2 +
        794025154*u*v +
        397655942*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        654563951*v^4 +
        1613338780*u*v^3 +
        1353262274*u^2*v^2 +
        502459332*u^3*v +
        108142078*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (69 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 68
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 69 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (1 +
        397655942*v^2 +
        796598614*u*v +
        399112863*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        108142078*v^4 +
        362677292*u*v^3 +
        933916154*u^2*v^2 +
        1230744828*u^3*v +
        551534079*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (69 / 32) ≤ w) (hr : w ≤ (73 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 69
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 73 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (16 +
        24944553*v^2 +
        50295884*u*v +
        25521522*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (256 +
        2154429*v^4 +
        23858208*u*v^3 +
        93078434*u^2*v^2 +
        127964172*u^3*v +
        56759708*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (73 / 32) ≤ w) (hr : w ≤ (81 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 73
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 81 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (64 +
        25521522*v^2 +
        52537364*u*v +
        27696606*u^2) / 2048 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        56759708*v^4 +
        425188152*u*v^3 +
        1133982872*u^2*v^2 +
        1262999928*u^3*v +
        500168556*u^4) / 16777216 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (81 / 32) ≤ w) (hr : w ≤ (97 / 32)) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 81
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 97 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (256 +
        27696606*v^2 +
        61104908*u*v +
        36131358*u^2) / 8192 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        500168556*v^4 +
        3476022816*u*v^3 +
        8811034808*u^2*v^2 +
        9630291648*u^3*v +
        3838679996*u^4) / 268435456 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (97 / 32) ≤ w) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  let u : ℝ := 32*w - 97
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_left (K := 170191) (by norm_num)
  · calc
      0 < (578101744 +
        11157808*u +
        170191*u^2) / 512 := by positivity
      _ = _ := by
        dsimp only [u]
        ring
  · calc
      0 < (982702079232 +
        91590853376*u +
        2952239840*u^2 +
        38118240*u^3 +
        170191*u^4) / 1048576 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (1 / 32) ≤ w) :
    Under 0 ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3) ((-2142483) + 1344929*w) 170191 ((w - (1 / 32))^2) (w^2) := by
  rcases le_total w ((65 / 32) : ℝ) with l0 | r0
  · rcases le_total w ((7 / 16) : ℝ) with l1 | r1
    · rcases le_total w ((9 / 32) : ℝ) with l2 | r2
      · exact checkstrip_0 w hl l2
      · rcases le_total w ((13 / 32) : ℝ) with l3 | r3
        · exact checkstrip_1 w r2 l3
        · exact checkstrip_2 w r3 l1
    · rcases le_total w ((17 / 32) : ℝ) with l2 | r2
      · rcases le_total w ((15 / 32) : ℝ) with l3 | r3
        · exact checkstrip_3 w r1 l3
        · exact checkstrip_4 w r3 l2
      · rcases le_total w ((33 / 32) : ℝ) with l3 | r3
        · exact checkstrip_5 w r2 l3
        · exact checkstrip_6 w r3 l0
  · rcases le_total w ((69 / 32) : ℝ) with l1 | r1
    · rcases le_total w ((67 / 32) : ℝ) with l2 | r2
      · exact checkstrip_7 w r0 l2
      · rcases le_total w ((17 / 8) : ℝ) with l3 | r3
        · exact checkstrip_8 w r2 l3
        · exact checkstrip_9 w r3 l1
    · rcases le_total w ((81 / 32) : ℝ) with l2 | r2
      · rcases le_total w ((73 / 32) : ℝ) with l3 | r3
        · exact checkstrip_10 w r1 l3
        · exact checkstrip_11 w r3 l2
      · rcases le_total w ((97 / 32) : ℝ) with l3 | r3
        · exact checkstrip_12 w r2 l3
        · exact checkstrip_13 w r3

theorem certifiedRow : TotalProof (1 / 4) (915610 / 4000000) := by
  refine ⟨-144213, 673325, 794145, -493832, -2142483, 1344929, 170191, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (1 / 4)) (K := 170191)
    (P := fun w => ((-144213) + 673325*w + 794145*w^2 + (-493832)*w^3))
    (B := fun w => ((-2142483) + 1344929*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((1 / 4) : ℝ)^2/2 = (1 / 32) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((1 / 4) : ℝ)^2/2 = (1 / 32) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T1_4
end
