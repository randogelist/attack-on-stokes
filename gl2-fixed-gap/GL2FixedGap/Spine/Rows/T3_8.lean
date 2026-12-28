import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cap

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.T3_8

private theorem checkcap_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        1599345*v +
        827294*u) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1017293*v^3 +
        3148069*u*v^2 +
        1761825*u^2*v +
        275197*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (3 / 2)) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 2*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        1654589*v +
        882538*u) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        550395*v^3 +
        714951*u*v^2 +
        3722*u^2*v +
        203*u^3) / 2 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_2 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ (25 / 16)) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 16*w - 24
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 25 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        7060311*v +
        6288260*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        104447*v^3 +
        114109*u*v^2 +
        5579805*u^2*v +
        5731180*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_3 (w : ℝ) (hl : (25 / 16) ≤ w) (hr : w ≤ (13 / 8)) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 16*w - 25
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 26 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        6288260*v +
        5516209*u) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        5731180*v^3 +
        28807275*u*v^2 +
        46569049*u^2*v +
        23653991*u^3) / 1024 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_4 (w : ℝ) (hl : (13 / 8) ≤ w) (hr : w ≤ (7 / 4)) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 8*w - 13
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 14 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        2758104*v +
        1986053*u) / 8 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        2956748*v^3 +
        14968475*u*v^2 +
        24382281*u^2*v +
        12531591*u^3) / 128 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_5 (w : ℝ) (hl : (7 / 4) ≤ w) (hr : w ≤ 2) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 4*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 8 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        993026*v +
        220975*u) / 4 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1566448*v^3 +
        8002467*u*v^2 +
        13204933*u^2*v +
        6929951*u^3) / 16 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_6 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        42212814439*v^3 +
        410112019045*u*v^2 +
        346508350804*u^2*v +
        45927765382*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_7 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        246520*v^2 +
        951567*u*v +
        652793*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1020977*v^4 +
        4249905*u*v^3 +
        7000496*u^2*v^2 +
        5520806*u^3*v +
        1775365*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_8 (w : ℝ) (hl : 4 ≤ w) (hr : w ≤ 5) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 5 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        652793*v^2 +
        1659605*u*v +
        954558*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        1775365*v^4 +
        8682114*u*v^3 +
        16484420*u^2*v^2 +
        14314087*u^3*v +
        4762543*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_9 (w : ℝ) (hl : 5 ≤ w) (hr : w ≤ 6) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 1*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        954558*v^2 +
        2158627*u*v +
        1151815*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        4762543*v^4 +
        23786257*u*v^3 +
        44900930*u^2*v^2 +
        37887898*u^3*v +
        12036809*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_10 (w : ℝ) (hl : 6 ≤ w) (hr : w ≤ 7) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 1*w - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 7 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (1 +
        1151815*v^2 +
        2448633*u*v +
        1244564*u^2) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1 +
        12036809*v^4 +
        58406574*u*v^3 +
        106456958*u^2*v^2 +
        86340575*u^3*v +
        26279509*u^4) / 1 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkcap_11 (w : ℝ) (hl : 7 ≤ w) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 1*w - 7
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 26127) (by norm_num)
  · calc
      0 < (1197476991855 +
        1861597574838*u +
        662702043791*u^2 +
        67318619184*u^3) / 1 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkcap (w : ℝ) (hl : 0 ≤ w) :
    Under 1000000 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w ((25 / 16) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkcap_0 w hl l2
      · rcases le_total w ((3 / 2) : ℝ) with l3 | r3
        · exact checkcap_1 w r2 l3
        · exact checkcap_2 w r3 l1
    · rcases le_total w ((13 / 8) : ℝ) with l2 | r2
      · exact checkcap_3 w r1 l2
      · rcases le_total w ((7 / 4) : ℝ) with l3 | r3
        · exact checkcap_4 w r2 l3
        · exact checkcap_5 w r3 l0
  · rcases le_total w (5 : ℝ) with l1 | r1
    · rcases le_total w (3 : ℝ) with l2 | r2
      · exact checkcap_6 w r0 l2
      · rcases le_total w (4 : ℝ) with l3 | r3
        · exact checkcap_7 w r2 l3
        · exact checkcap_8 w r3 l1
    · rcases le_total w (6 : ℝ) with l2 | r2
      · exact checkcap_9 w r1 l2
      · rcases le_total w (7 : ℝ) with l3 | r3
        · exact checkcap_10 w r2 l3
        · exact checkcap_11 w r3

private theorem checksmall_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (9 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  let u : ℝ := 128*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (9 +
        204716287*v +
        197767828*u) / 1152 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (729 +
        9067036671*v^3 +
        30747058173*u*v^2 +
        30450537405*u^2*v +
        8887911876*u^3) / 382205952 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checksmall (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (9 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 0 (w^2) := by
  exact checksmall_0 w hl hr

private theorem checkstrip_0 (w : ℝ) (hl : (9 / 128) ≤ w) (hr : w ≤ (41 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 41 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (1024 +
        197767828*v^2 +
        370830024*u*v +
        173480228*u^2) / 131072 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        8887911876*v^4 +
        22087463408*u*v^3 +
        19439436856*u^2*v^2 +
        7120349616*u^3*v +
        933972388*u^4) / 549755813888 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_1 (w : ℝ) (hl : (41 / 128) ≤ w) (hr : w ≤ (57 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 41
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 57 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (256 +
        173480228*v^2 +
        335025672*u*v +
        161649952*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        933972388*v^4 +
        2043659520*u*v^3 +
        1447699816*u^2*v^2 +
        396092000*u^3*v +
        61423572*u^4) / 34359738368 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_2 (w : ℝ) (hl : (57 / 128) ≤ w) (hr : w ≤ (73 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 57
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 73 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (256 +
        161649952*v^2 +
        311574136*u*v +
        150028692*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        61423572*v^4 +
        95296576*u*v^3 +
        545313544*u^2*v^2 +
        959590048*u^3*v +
        451493764*u^4) / 34359738368 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_3 (w : ℝ) (hl : (73 / 128) ≤ w) (hr : w ≤ (137 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 73
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 137 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (4096 +
        150028692*v^2 +
        253990376*u*v +
        105633812*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (16777216 +
        451493764*v^4 +
        5191515088*u*v^3 +
        18873678424*u^2*v^2 +
        19021053776*u^3*v +
        5743526212*u^4) / 8796093022208 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_4 (w : ℝ) (hl : (137 / 128) ≤ w) (hr : w ≤ (265 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 137
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 265 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (16384 +
        105633812*v^2 +
        125822120*u*v +
        26876820*u^2) / 2097152 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        5743526212*v^4 +
        30880206992*u*v^3 +
        43266161176*u^2*v^2 +
        4600088464*u^3*v +
        168680644*u^4) / 140737488355328 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_5 (w : ℝ) (hl : (265 / 128) ≤ w) (hr : w ≤ (281 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 265
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 281 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (256 +
        26876820*v^2 +
        44745080*u*v +
        17972768*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        168680644*v^4 +
        184051840*u*v^3 +
        16290088*u^2*v^2 +
        238206944*u^3*v +
        240632308*u^4) / 34359738368 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_6 (w : ℝ) (hl : (281 / 128) ≤ w) (hr : w ≤ (297 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 281
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 297 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (256 +
        17972768*v^2 +
        27145992*u*v +
        9277732*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        240632308*v^4 +
        1686851520*u*v^3 +
        4362223816*u^2*v^2 +
        4722859040*u^3*v +
        1810198692*u^4) / 34359738368 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_7 (w : ℝ) (hl : (297 / 128) ≤ w) (hr : w ≤ (313 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 297
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 313 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_left (K := 26127) (by norm_num)
  · calc
      0 < (256 +
        9277732*v^2 +
        9964936*u*v +
        791712*u^2) / 32768 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        1810198692*v^4 +
        9758730496*u*v^3 +
        19469838184*u^2*v^2 +
        17014093408*u^3*v +
        5496131284*u^4) / 34359738368 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_8 (w : ℝ) (hl : (313 / 128) ≤ w) (hr : w ≤ (321 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 313
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 321 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_vertex (K := 26127) (by norm_num)
  · calc
      0 < (512 +
        138582946288242*v^3 +
        533766089823902*u*v^2 +
        520125727392806*u^2*v +
        127096779671034*u^3) / 67108864 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_9 (w : ℝ) (hl : (321 / 128) ≤ w) (hr : w ≤ (329 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 321
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 329 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (64 +
        67021104*v^2 +
        395144048*u*v +
        326450816*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        2662585819534*v^4 +
        9269203033112*u*v^3 +
        11979458281844*u^2*v^2 +
        6810444590296*u^3*v +
        1437710538222*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_10 (w : ℝ) (hl : (329 / 128) ≤ w) (hr : w ≤ (345 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 329
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 345 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (256 +
        326450816*v^2 +
        1168416800*u*v +
        835277472*u^2) / 2097152 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (65536 +
        1437710538222*v^4 +
        3631637278072*u*v^3 +
        2966199566036*u^2*v^2 +
        862104751352*u^3*v +
        91544184238*u^4) / 17592186044416 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_11 (w : ℝ) (hl : (345 / 128) ≤ w) (hr : w ≤ (353 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 345
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 353 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (64 +
        835277472*v^2 +
        1921624016*u*v +
        1084674416*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        91544184238*v^4 +
        118212729752*u*v^3 +
        37660688180*u^2*v^2 +
        96937966168*u^3*v +
        86052839694*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_12 (w : ℝ) (hl : (353 / 128) ≤ w) (hr : w ≤ (361 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 353
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 361 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (64 +
        1084674416*v^2 +
        2417073648*u*v +
        1330727104*u^2) / 524288 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (4096 +
        86052839694*v^4 +
        591484751384*u*v^3 +
        1521301043828*u^2*v^2 +
        1622865299160*u^3*v +
        607103183214*u^4) / 1099511627776 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_13 (w : ℝ) (hl : (361 / 128) ≤ w) (hr : w ≤ (393 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 361
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 393 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (1024 +
        1330727104*v^2 +
        3638976448*u*v +
        2281495296*u^2) / 8388608 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (1048576 +
        607103183214*v^4 +
        5650602467640*u*v^3 +
        18034376233748*u^2*v^2 +
        22245144782904*u^3*v +
        9281663978734*u^4) / 281474976710656 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_14 (w : ℝ) (hl : (393 / 128) ≤ w) (hr : w ≤ (521 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 393
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 521 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (16384 +
        2281495296*v^2 +
        8259047168*u*v +
        5549487104*u^2) / 134217728 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        9281663978734*v^4 +
        96652700443064*u*v^3 +
        346090929575828*u^2*v^2 +
        491150193966520*u^3*v +
        239443714013934*u^4) / 72057594037927936 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_15 (w : ℝ) (hl : (521 / 128) ≤ w) (hr : w ≤ (649 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 521
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 649 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (16384 +
        5549487104*v^2 +
        13938901248*u*v +
        7961349376*u^2) / 134217728 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        239443714013934*v^4 +
        1424399518144952*u*v^3 +
        3145838902111124*u^2*v^2 +
        3056107538707896*u^3*v +
        1102237853886702*u^4) / 72057594037927936 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_16 (w : ℝ) (hl : (649 / 128) ≤ w) (hr : w ≤ (777 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 649
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 777 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (16384 +
        7961349376*v^2 +
        17906496256*u*v +
        9517082112*u^2) / 134217728 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        1102237853886702*v^4 +
        5761795292385720*u*v^3 +
        11262902163144596*u^2*v^2 +
        9757276950179256*u^3*v +
        3160945638692590*u^4) / 72057594037927936 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_17 (w : ℝ) (hl : (777 / 128) ≤ w) (hr : w ≤ (905 / 128)) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 777
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 905 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  apply under_right (K := 26127) (by norm_num)
  · calc
      0 < (16384 +
        9517082112*v^2 +
        20161832192*u*v +
        10216685312*u^2) / 134217728 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring
  · calc
      0 < (268435456 +
        3160945638692590*v^4 +
        15530288159361464*u*v^3 +
        28581935790691220*u^2*v^2 +
        23352750396204472*u^3*v +
        7147170539341038*u^4) / 72057594037927936 := by positivity
      _ = _ := by
        dsimp only [u, v]
        ring

private theorem checkstrip_18 (w : ℝ) (hl : (905 / 128) ≤ w) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  let u : ℝ := 128*w - 905
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  apply under_vertex (K := 26127) (by norm_num)
  · calc
      0 < (160846613079088707 +
        2002727412468873*u +
        5415216520201*u^2 +
        4207413699*u^3) / 131072 := by positivity
      _ = _ := by
        dsimp only [u]
        ring

private theorem checkstrip (w : ℝ) (hl : (9 / 128) ≤ w) :
    Under 0 ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3) ((-1599346) + 772051*w) 26127 ((w - (9 / 128))^2) (w^2) := by
  rcases le_total w ((321 / 128) : ℝ) with l0 | r0
  · rcases le_total w ((137 / 128) : ℝ) with l1 | r1
    · rcases le_total w ((57 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((41 / 128) : ℝ) with l3 | r3
        · exact checkstrip_0 w hl l3
        · exact checkstrip_1 w r3 l2
      · rcases le_total w ((73 / 128) : ℝ) with l3 | r3
        · exact checkstrip_2 w r2 l3
        · exact checkstrip_3 w r3 l1
    · rcases le_total w ((281 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((265 / 128) : ℝ) with l3 | r3
        · exact checkstrip_4 w r1 l3
        · exact checkstrip_5 w r3 l2
      · rcases le_total w ((297 / 128) : ℝ) with l3 | r3
        · exact checkstrip_6 w r2 l3
        · rcases le_total w ((313 / 128) : ℝ) with l4 | r4
          · exact checkstrip_7 w r3 l4
          · exact checkstrip_8 w r4 l0
  · rcases le_total w ((393 / 128) : ℝ) with l1 | r1
    · rcases le_total w ((345 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((329 / 128) : ℝ) with l3 | r3
        · exact checkstrip_9 w r0 l3
        · exact checkstrip_10 w r3 l2
      · rcases le_total w ((353 / 128) : ℝ) with l3 | r3
        · exact checkstrip_11 w r2 l3
        · rcases le_total w ((361 / 128) : ℝ) with l4 | r4
          · exact checkstrip_12 w r3 l4
          · exact checkstrip_13 w r4 l1
    · rcases le_total w ((649 / 128) : ℝ) with l2 | r2
      · rcases le_total w ((521 / 128) : ℝ) with l3 | r3
        · exact checkstrip_14 w r1 l3
        · exact checkstrip_15 w r3 l2
      · rcases le_total w ((777 / 128) : ℝ) with l3 | r3
        · exact checkstrip_16 w r2 l3
        · rcases le_total w ((905 / 128) : ℝ) with l4 | r4
          · exact checkstrip_17 w r3 l4
          · exact checkstrip_18 w r4

theorem certifiedRow : TotalProof (3 / 8) (716032 / 4000000) := by
  refine ⟨-17294, -96190, 1482434, -644148, -1599346, 772051, 26127, by norm_num, ?_⟩
  intro x y hx hy
  refine total_bound (t := (3 / 8)) (K := 26127)
    (P := fun w => ((-17294) + (-96190)*w + 1482434*w^2 + (-644148)*w^3))
    (B := fun w => ((-1599346) + 772051*w))
    (by norm_num) checkcap ?_ ?_ hx hy
  · have eq : ((3 / 8) : ℝ)^2/2 = (9 / 128) := by norm_num
    simp only [eq]
    exact checksmall
  · have eq : ((3 / 8) : ℝ)^2/2 = (9 / 128) := by norm_num
    simp only [eq]
    exact checkstrip

end GL2FixedGap.Rows.T3_8
end
