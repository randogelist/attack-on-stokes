import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cubic

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.D3_5

private theorem checkD_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      26*v^3 +
      16957*u*v^2 +
      17110*u^2*v +
      4322*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      4322*v^3 +
      8822*u*v^2 +
      381*u^2*v +
      24*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (17 / 8)) :
    0 < (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 8*w - 16
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 17 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      12799*v^3 +
      18621*u*v^2 +
      63901*u^2*v +
      62222*u^3) / 512 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_3 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (9 / 4)) :
    0 < (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 8*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 18 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      62222*v^3 +
      309431*u*v^2 +
      509681*u^2*v +
      266615*u^3) / 512 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_4 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    0 < (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      33326*v^3 +
      172519*u*v^2 +
      290017*u^2*v +
      154967*u^3) / 64 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_5 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    0 < (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      19370*v^3 +
      101831*u*v^2 +
      174245*u^2*v +
      95927*u^3) / 8 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_6 (w : ℝ) (hl : 3 ≤ w) :
    0 < (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (11991 +
      28384*u +
      20561*u^2 +
      4143*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      ring

private theorem checkD (w : ℝ) (hl : 0 ≤ w) :
    0 < (27+16879*w+(-16726)*w^2+4143*w^3) := by
  rcases le_total w ((17 / 8) : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkD_0 w hl l1
    · rcases le_total w (2 : ℝ) with l2 | r2
      · exact checkD_1 w r1 l2
      · exact checkD_2 w r2 l0
  · rcases le_total w ((5 / 2) : ℝ) with l1 | r1
    · rcases le_total w ((9 / 4) : ℝ) with l2 | r2
      · exact checkD_3 w r0 l2
      · exact checkD_4 w r2 l1
    · rcases le_total w (3 : ℝ) with l2 | r2
      · exact checkD_5 w r1 l2
      · exact checkD_6 w r2

private theorem checkE1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (21 / 16)) :
    0 < 3*(27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2) := by
  let u : ℝ := 16*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (85766121 +
      34141634559*v^6 +
      348714434554*u*v^5 +
      2944332660721*u^2*v^4 +
      9850031243244*u^3*v^3 +
      13358577568753*u^4*v^2 +
      6764266161082*u^5*v +
      911449979472*u^6) / 1332330312499200 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE1 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (21 / 16)) :
    0 < 3*(27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2) := by
  exact checkE1_0 w hl hr

private theorem checkE2_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (21 / 16)) :
    0 < 3*(27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+2*(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2)+((-12221)+2575*(w^2)+733*(w^2)^2)*((w+(3 / 5))^2)^2 := by
  let u : ℝ := 16*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (37822859361 +
      271493472714751*v^8 +
      2635584132612088*u*v^7 +
      19635879559561188*u^2*v^6 +
      82804375281467336*u^3*v^5 +
      186385322572775354*u^4*v^4 +
      227601694542430152*u^5*v^3 +
      145194888050885092*u^6*v^2 +
      41815751813980984*u^7*v +
      4011584982878550*u^8) / 3760369073997742080000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE2 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (21 / 16)) :
    0 < 3*(27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+2*(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2)+((-12221)+2575*(w^2)+733*(w^2)^2)*((w+(3 / 5))^2)^2 := by
  exact checkE2_0 w hl hr

private theorem checkboundary_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (21 / 64)) :
    0 < (27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2)+((-12221)+2575*(w^2)+733*(w^2)^2)*((w+(3 / 5))^2)^2+517*((w+(3 / 5))^2)^3 := by
  let u : ℝ := 64*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 21 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (37822859361 +
      40774746601282338815*v^8 +
      251483123050786848760*u*v^7 +
      657707677841807638500*u^2*v^6 +
      948726604129407860680*u^3*v^5 +
      823372024477825105850*u^4*v^4 +
      441340626413612957640*u^5*v^3 +
      144891915627359244260*u^6*v^2 +
      27729501037091735800*u^7*v +
      2540366113357122330*u^8) / 2640423724644814553088000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_1 (w : ℝ) (hl : (21 / 64) ≤ w) (hr : w ≤ (21 / 32)) :
    0 < (27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2)+((-12221)+2575*(w^2)+733*(w^2)^2)*((w+(3 / 5))^2)^2+517*((w+(3 / 5))^2)^3 := by
  let u : ℝ := 64*w - 21
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 42 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (37822859361 +
      2540366113357122330*v^8 +
      12916356776622221480*u*v^7 +
      41199905804072644020*u^2*v^6 +
      106168292782982970120*u^3*v^5 +
      184430454557541170650*u^4*v^4 +
      191146529890744929480*u^5*v^3 +
      111197656220661783780*u^6*v^2 +
      33049244878486678520*u^7*v +
      3918917663936125695*u^8) / 2640423724644814553088000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_2 (w : ℝ) (hl : (21 / 32) ≤ w) (hr : w ≤ (63 / 64)) :
    0 < (27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2)+((-12221)+2575*(w^2)+733*(w^2)^2)*((w+(3 / 5))^2)^2+517*((w+(3 / 5))^2)^3 := by
  let u : ℝ := 64*w - 42
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 63 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (37822859361 +
      3918917663936125695*v^8 +
      29653437744491332600*u*v^7 +
      87427006282694362340*u^2*v^6 +
      122763888407699791560*u^3*v^5 +
      80223746521989695450*u^4*v^4 +
      30162465174431894920*u^5*v^3 +
      39844055616885947700*u^6*v^2 +
      44775884301219036040*u^7*v +
      15948825573067970810*u^8) / 2640423724644814553088000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_3 (w : ℝ) (hl : (63 / 64) ≤ w) (hr : w ≤ (21 / 16)) :
    0 < (27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2)+((-12221)+2575*(w^2)+733*(w^2)^2)*((w+(3 / 5))^2)^2+517*((w+(3 / 5))^2)^3 := by
  let u : ℝ := 64*w - 63
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 84 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (37822859361 +
      15948825573067970810*v^8 +
      210405324867868496920*u*v^7 +
      1199250139583432173860*u^2*v^6 +
      3831865777660251373000*u^3*v^5 +
      7494679469285624824250*u^4*v^4 +
      9193376593747837116360*u^5*v^3 +
      6916690902980935630820*u^6*v^2 +
      2923110499560583200760*u^7*v +
      532195734444211634175*u^8) / 2640423724644814553088000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (21 / 16)) :
    0 < (27+16879*(w^2)+(-16726)*(w^2)^2+4143*(w^2)^3)+(5880+20808*(w^2)+(-8834)*(w^2)^2)*((w+(3 / 5))^2)+((-12221)+2575*(w^2)+733*(w^2)^2)*((w+(3 / 5))^2)^2+517*((w+(3 / 5))^2)^3 := by
  rcases le_total w ((21 / 32) : ℝ) with l0 | r0
  · rcases le_total w ((21 / 64) : ℝ) with l1 | r1
    · exact checkboundary_0 w hl l1
    · exact checkboundary_1 w r1 l0
  · rcases le_total w ((63 / 64) : ℝ) with l1 | r1
    · exact checkboundary_2 w r0 l1
    · exact checkboundary_3 w r1 hr

private theorem checkT0_0 (w : ℝ) (hl : (441 / 256) ≤ w) (hr : w ≤ (569 / 256)) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 256*w - 441
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 569 - 256*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (9223372036854775808 +
      253863555473950499827652663768591762*v^9 +
      7482762439866995974751123783362747298*u*v^8 +
      43942367962418821490765812228361385096*u^2*v^7 +
      121202226467412799506731732618440482280*u^3*v^6 +
      192104145253560398455943639897460949468*u^4*v^5 +
      188422171588966341962923620057931110108*u^5*v^4 +
      116406440672588824552527858320853190632*u^6*v^3 +
      44110619072212308355984858476382753416*u^7*v^2 +
      9364455773567851772325134283574060578*u^8*v +
      853508698461253860219258937626111762*u^9) / 10889035741470030830827987437816582766592 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_1 (w : ℝ) (hl : (569 / 256) ≤ w) (hr : w ≤ (697 / 256)) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 256*w - 569
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 697 - 256*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (9223372036854775808 +
      853508698461253860219258937626111762*v^9 +
      5998700798734717711621526593695951138*u*v^8 +
      17184579273547235870355996957357877896*u^2*v^7 +
      25881025064746687998187126672957676520*u^3*v^6 +
      22234235123224537435683291436906282716*u^4*v^5 +
      11861076300001467097283073723364447196*u^5*v^4 +
      5530117516374417855286243707088979432*u^6*v^3 +
      3198823255136504139710278118558517384*u^7*v^2 +
      1383151537828419016264679933325816738*u^8*v +
      245981780126339980227962343453503634*u^9) / 10889035741470030830827987437816582766592 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_2 (w : ℝ) (hl : (697 / 256) ≤ w) (hr : w ≤ (825 / 256)) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 256*w - 697
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 825 - 256*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (9223372036854775808 +
      245981780126339980227962343453503634*v^9 +
      3044520504445700627838642248837248674*u*v^8 +
      16489774988074757032301976642649972872*u^2*v^7 +
      49640192063654176992204192220993231336*u^3*v^6 +
      90448199322544481422506985469509581788*u^4*v^5 +
      102908803434119723401553340047396196572*u^5*v^4 +
      72762910506221390355219615256990270440*u^6*v^3 +
      30623542713179609805766110547642941064*u^7*v^2 +
      6908366370490068214662423672279056674*u^8*v +
      638189301367679066777174799737795090*u^9) / 10889035741470030830827987437816582766592 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_3 (w : ℝ) (hl : (825 / 256) ≤ w) (hr : w ≤ (889 / 256)) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 256*w - 825
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 889 - 256*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      638189301367679066777174799737795090*v^9 +
      5161372383218633294160647960320705378*u*v^8 +
      17899020866136497572418144381997797512*u^2*v^7 +
      34604562076118668615196298329313559272*u^3*v^6 +
      40558502793164397828478535785255636700*u^4*v^5 +
      29346297075031432110709853738121402716*u^5*v^4 +
      12858383073295087212985419359621011432*u^6*v^3 +
      3349953425883840644885345879409942408*u^7*v^2 +
      598937132534974033311646563675703458*u^8*v +
      90848235639244355443033765309297362*u^9) / 21267647932558653966460912964485513216 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_4 (w : ℝ) (hl : (889 / 256) ≤ w) (hr : w ≤ (953 / 256)) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 256*w - 889
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 953 - 256*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      90848235639244355443033765309297362*v^9 +
      1036331108971424364662961211891649058*u*v^8 +
      6849105237375443295695863065137507208*u^2*v^7 +
      28010020394733796942223698108287222248*u^3*v^6 +
      71267995642781253374792285629932760412*u^4*v^5 +
      114878940465182394904659676663780669404*u^5*v^4 +
      117725822793701764641167636698252515048*u^6*v^3 +
      74518143483229039525543818890280696456*u^7*v^2 +
      26624006373659953577376955302744854370*u^8*v +
      4114342860434186813809878369323660178*u^9) / 21267647932558653966460912964485513216 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_5 (w : ℝ) (hl : (953 / 256) ≤ w) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) (27+16879*w+(-16726)*w^2+4143*w^3) := by
  let u : ℝ := 256*w - 953
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (4114342860434186813809878369323660179 +
      162579365160120746045499219080751363*u +
      2354110222065462940352489688470124*u^2 +
      15387738811090485500771065063644*u^3 +
      51728507312046009362294122650*u^4 +
      94194849144130059222701674*u^5 +
      93887006050719170198652*u^6 +
      50590051105673029452*u^7 +
      14026929417671659*u^8 +
      1631649443691*u^9) / 1180591620717411303424 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT0 (w : ℝ) (hl : (441 / 256) ≤ w) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) (27+16879*w+(-16726)*w^2+4143*w^3) := by
  rcases le_total w ((825 / 256) : ℝ) with l0 | r0
  · rcases le_total w ((569 / 256) : ℝ) with l1 | r1
    · exact checkT0_0 w hl l1
    · rcases le_total w ((697 / 256) : ℝ) with l2 | r2
      · exact checkT0_1 w r1 l2
      · exact checkT0_2 w r2 l0
  · rcases le_total w ((889 / 256) : ℝ) with l1 | r1
    · exact checkT0_3 w r0 l1
    · rcases le_total w ((953 / 256) : ℝ) with l2 | r2
      · exact checkT0_4 w r1 l2
      · exact checkT0_5 w r2

private theorem checkT1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) ((27+16879*w+(-16726)*w^2+4143*w^3)+1000000) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      580030317886393758*v^9 +
      12162801687386005900*u*v^8 +
      75186760859938630039*u^2*v^7 +
      234032869717344223627*u^3*v^6 +
      433339659468210713033*u^4*v^5 +
      509457291369166486529*u^5*v^4 +
      385947941179959503824*u^6*v^3 +
      183248063175901448610*u^7*v^2 +
      49755204374394375534*u^8*v +
      5908576777189226286*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) ((27+16879*w+(-16726)*w^2+4143*w^3)+1000000) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      5908576777189226286*v^9 +
      56599177615011697614*u*v^8 +
      237999849100840025250*u^2*v^7 +
      577505647621650781100*u^3*v^6 +
      892278527070174077225*u^4*v^5 +
      911367138983549320689*u^5*v^4 +
      616034553704168146891*u^6*v^3 +
      266030061129114838371*u^7*v^2 +
      66683612922099333732*u^8*v +
      7403100751741946374*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) ((27+16879*w+(-16726)*w^2+4143*w^3)+1000000) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      7403100751741946374*v^9 +
      66572200609255701000*u*v^8 +
      265138762626365776515*u^2*v^7 +
      614705359998902175647*u^3*v^6 +
      915870155790440359209*u^4*v^5 +
      911392514939659060213*u^5*v^4 +
      607303915002334634940*u^6*v^3 +
      262082603018531438190*u^7*v^2 +
      66683379536726244998*u^8*v +
      7646641667858361750*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_3 (w : ℝ) (hl : 3 ≤ w) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) ((27+16879*w+(-16726)*w^2+4143*w^3)+1000000) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (7646641667858361751 +
      2136395473999010752*u +
      3894666767622501206*u^2 +
      2457579199152959446*u^3 +
      511284408295313175*u^4 +
      65082100752185046*u^5 +
      11337879071645903*u^6 +
      1943392996038248*u^7 +
      176722392092596*u^8 +
      6526597774764*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT1 (w : ℝ) (hl : 0 ≤ w) :
    0 < negDisc 517 ((-12221)+2575*w+733*w^2) (5880+20808*w+(-8834)*w^2) ((27+16879*w+(-16726)*w^2+4143*w^3)+1000000) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkT1_0 w hl l1
    · exact checkT1_1 w r1 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · exact checkT1_2 w r0 l1
    · exact checkT1_3 w r1

theorem certifiedRow : DirProof (3 / 5) (586 / 1000000) := by
  refine ⟨517, -12221, 2575, 733, 5880, 20808, -8834, 27, 16879, -16726, 4143, by norm_num, ?_⟩
  intro x y hx hy
  refine cubic_bound (t := (3 / 5)) (z₀ := (21 / 16)) (A := 517)
    (B := ((-12221)+2575*y+733*y^2)) (C := (5880+20808*y+(-8834)*y^2))
    (D := (27+16879*y+(-16726)*y^2+4143*y^3))
    (by norm_num) hx hy (by norm_num) (checkD y hy) (checkT1 y hy) ?_ ?_
  · intro h
    apply checkT0 y
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (21 / 16)) h 2
    rw [Real.sq_sqrt hy, show ((21 / 16) : ℝ)^2 = (441 / 256) by norm_num] at hh
    exact hh
  · intro h
    have hz := Real.sqrt_nonneg y
    have ei := checkE1 _ hz h
    have ej := checkE2 _ hz h
    have ek := checkboundary _ hz h
    rw [Real.sq_sqrt hy] at ei ej ek
    exact ⟨ei, ej, ek⟩

end GL2FixedGap.Rows.D3_5
end
