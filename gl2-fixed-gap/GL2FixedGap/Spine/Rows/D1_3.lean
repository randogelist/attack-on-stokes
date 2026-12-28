import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cubic

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.D1_3

private theorem checkD_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      9205*v^3 +
      151281*u*v^2 +
      153283*u^2*v +
      40126*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      40126*v^3 +
      87473*u*v^2 +
      19661*u^2*v +
      1233*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (17 / 8)) :
    0 < (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 8*w - 16
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 17 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      631807*v^3 +
      873853*u*v^2 +
      267085*u^2*v +
      53958*u^3) / 512 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_3 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (9 / 4)) :
    0 < (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 8*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 18 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      53958*v^3 +
      56663*u*v^2 +
      453009*u^2*v +
      479223*u^3) / 512 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_4 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    0 < (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      59902*v^3 +
      425871*u*v^2 +
      966193*u^2*v +
      629143*u^3) / 64 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_5 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    0 < (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      78642*v^3 +
      466235*u*v^2 +
      887001*u^2*v +
      528327*u^3) / 8 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_6 (w : ℝ) (hl : 3 ≤ w) :
    0 < (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (66041 +
      174495*u +
      138607*u^2 +
      28919*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      ring

private theorem checkD (w : ℝ) (hl : 0 ≤ w) :
    0 < (9206+123666*w+(-121664)*w^2+28919*w^3) := by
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

private theorem checkE1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2) := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1771561 +
      32417513471*v^6 +
      193168539642*u*v^5 +
      1401310277617*u^2*v^4 +
      5122654664684*u^3*v^3 +
      8463982670481*u^4*v^2 +
      5947923699202*u^5*v +
      1137829268622*u^6) / 2089818390528 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE1 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2) := by
  exact checkE1_0 w hl hr

private theorem checkE2_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+2*((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2 := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      33602783936511*v^8 +
      207076110368760*u*v^7 +
      1314753739751396*u^2*v^6 +
      6245719539974088*u^3*v^5 +
      17142220651704250*u^4*v^4 +
      25649739513659336*u^5*v^3 +
      18653151529146276*u^6*v^2 +
      4771906223500312*u^7*v +
      108897696716004*u^8) / 291303965092478976 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE2 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+2*((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2 := by
  exact checkE2_0 w hl hr

private theorem checkboundary_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 32)) :
    0 < (9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2+37469*((w+(1 / 3))^2)^3 := by
  let u : ℝ := 32*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      5212977041820876799*v^8 +
      33080921888659603448*u*v^7 +
      88545758102178234340*u^2*v^6 +
      128498473868235636680*u^3*v^5 +
      108115700992789446586*u^4*v^4 +
      52270624183456497608*u^5*v^3 +
      13549253953437823972*u^6*v^2 +
      1682183808530476664*u^7*v +
      111917323779600172*u^8) / 171818069906706319540224 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_1 (w : ℝ) (hl : (11 / 32) ≤ w) (hr : w ≤ (11 / 16)) :
    0 < (9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2+37469*((w+(1 / 3))^2)^3 := by
  let u : ℝ := 32*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 22 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      111917323779600172*v^8 +
      108493371943126088*u*v^7 +
      2533420897326369940*u^2*v^6 +
      19155944394498227336*u^3*v^5 +
      52700632609112635546*u^4*v^4 +
      72015710721848443592*u^5*v^3 +
      52631077748832266980*u^6*v^2 +
      19614673582687409144*u^7*v +
      2921177157050100991*u^8) / 171818069906706319540224 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_2 (w : ℝ) (hl : (11 / 16) ≤ w) (hr : w ≤ (33 / 32)) :
    0 < (9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2+37469*((w+(1 / 3))^2)^3 := by
  let u : ℝ := 32*w - 22
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      2921177157050100991*v^8 +
      27124160930114206712*u*v^7 +
      105197489180819849956*u^2*v^6 +
      220612007676841636040*u^3*v^5 +
      270018003064202768026*u^4*v^4 +
      193325386546459685384*u^5*v^3 +
      76303556988750877972*u^6*v^2 +
      14395814778251854184*u^7*v +
      1020547205967552844*u^8) / 171818069906706319540224 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_3 (w : ℝ) (hl : (33 / 32) ≤ w) (hr : w ≤ (143 / 128)) :
    0 < (9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2+37469*((w+(1 / 3))^2)^3 := by
  let u : ℝ := 128*w - 132
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 143 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      66882581690289543249919*v^8 +
      432964787576017053417464*u*v^7 +
      1174868311765905296506852*u^2*v^6 +
      1722172422458074233610184*u^3*v^5 +
      1463799761001693378776506*u^4*v^4 +
      722854826171643186612680*u^5*v^3 +
      204030227330398772967076*u^6*v^2 +
      37350298508131068035672*u^7*v +
      5761456329243673943116*u^8) / 11260269029405905357388120064 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_4 (w : ℝ) (hl : (143 / 128) ≤ w) (hr : w ≤ (77 / 64)) :
    0 < (9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2+37469*((w+(1 / 3))^2)^3 := by
  let u : ℝ := 128*w - 143
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 154 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      5761456329243673943116*v^8 +
      54833002759767715054184*u*v^7 +
      326409157091855302096660*u^2*v^6 +
      1169215262611298300511752*u^3*v^5 +
      2471812645585403656976026*u^4*v^4 +
      3127231569004814612914376*u^5*v^3 +
      2337025651162937554658020*u^6*v^2 +
      954246845252814568569848*u^7*v +
      164517772862920133143807*u^8) / 11260269029405905357388120064 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_5 (w : ℝ) (hl : (77 / 64) ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2+37469*((w+(1 / 3))^2)^3 := by
  let u : ℝ := 64*w - 77
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      642647550245781770092*v^8 +
      7968487727361148665272*u*v^7 +
      41907085412068015198948*u^2*v^6 +
      122240466386188755570632*u^3*v^5 +
      217048047975439862521786*u^4*v^4 +
      241093972314348130140104*u^5*v^3 +
      164141675143714105720804*u^6*v^2 +
      62795789107482779975672*u^7*v +
      10359262857578172907519*u^8) / 43985425896116817802297344 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (9206+123666*(w^2)+(-121664)*(w^2)^2+28919*(w^2)^3)+((-1236)+391676*(w^2)+(-115383)*(w^2)^2)*((w+(1 / 3))^2)+((-211928)+(-43246)*(w^2)+21781*(w^2)^2)*((w+(1 / 3))^2)^2+37469*((w+(1 / 3))^2)^3 := by
  rcases le_total w ((33 / 32) : ℝ) with l0 | r0
  · rcases le_total w ((11 / 32) : ℝ) with l1 | r1
    · exact checkboundary_0 w hl l1
    · rcases le_total w ((11 / 16) : ℝ) with l2 | r2
      · exact checkboundary_1 w r1 l2
      · exact checkboundary_2 w r2 l0
  · rcases le_total w ((143 / 128) : ℝ) with l1 | r1
    · exact checkboundary_3 w r0 l1
    · rcases le_total w ((77 / 64) : ℝ) with l2 | r2
      · exact checkboundary_4 w r1 l2
      · exact checkboundary_5 w r2 hr

private theorem checkT0_0 (w : ℝ) (hl : (121 / 64) ≤ w) (hr : w ≤ (185 / 64)) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 64*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 185 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      1275630759486461499153209482283340994*v^9 +
      15276883776864590681279609525362154386*u*v^8 +
      70205614873700032930928091901048762696*u^2*v^7 +
      171333777484428038565665651542043370664*u^3*v^6 +
      250855873724372679045892495279011963260*u^4*v^5 +
      232256250646654008803115416428946746364*u^5*v^4 +
      138031372917228429304796955754420320680*u^6*v^3 +
      51622799387533564358791900365310279752*u^7*v^2 +
      11203309426938755528524865891102441682*u^8*v +
      1087473556254846363472012566840145282*u^9) / 81129638414606681695789005144064 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_1 (w : ℝ) (hl : (185 / 64) ≤ w) (hr : w ≤ (249 / 64)) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 64*w - 185
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 249 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      1087473556254846363472012566840145282*v^9 +
      8371214585648479013971360312020173394*u*v^8 +
      28966040657211352242363855732652133448*u^2*v^7 +
      60699392494357608776697114473027756968*u^3*v^6 +
      85458990333940055264508993597805412348*u^4*v^5 +
      81194906865994016730481297496845683324*u^5*v^4 +
      48412149169658453388073512811368413352*u^6*v^3 +
      15495474816058957330241140542109047624*u^7*v^2 +
      1912592580654662974038666134142642066*u^8*v +
      81640685668998844095100139441952322*u^9) / 81129638414606681695789005144064 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_2 (w : ℝ) (hl : (249 / 64) ≤ w) (hr : w ≤ (257 / 64)) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 64*w - 249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 257 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (134217728 +
      81640685668998844095100139441952322*v^9 +
      587537869816780424708055645081937002*u*v^8 +
      1810203881558185196574518523383934216*u^2*v^7 +
      3104280896375182520126905640573011272*u^3*v^6 +
      3231512176302915314932162910713139388*u^4*v^5 +
      2109957972675653317012937063737699340*u^5*v^4 +
      897513105047722088152874824790225896*u^6*v^3 +
      285986084970112588974236199701644008*u^7*v^2 +
      81498865120780361380259714522678802*u^8*v +
      14605889900980547317861064350676314*u^9) / 604462909807314587353088 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_3 (w : ℝ) (hl : (257 / 64) ≤ w) (hr : w ≤ (265 / 64)) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 64*w - 257
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 265 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (134217728 +
      14605889900980547317861064350676314*v^9 +
      181407153096869490341239443789494850*u*v^8 +
      1085252388778825620662074033836172392*u^2*v^7 +
      3793577204465381480499979188147247400*u^3*v^6 +
      8296614315859627227465833565996430988*u^4*v^5 +
      11705604184701379518535785352237262300*u^5*v^4 +
      10675910979838523189695058295455821768*u^6*v^3 +
      6093305335217520808125114915081335368*u^7*v^2 +
      1982723618073095065210396893966099946*u^8*v +
      281213315010007945854184454942898802*u^9) / 604462909807314587353088 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_4 (w : ℝ) (hl : (265 / 64) ≤ w) (hr : w ≤ (281 / 64)) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 64*w - 265
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 281 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      281213315010007945854184454942898802*v^9 +
      3627312269124024407642186495526067762*u*v^8 +
      20315601736604094559157172151451755912*u^2*v^7 +
      64929455253421670696199495754765706920*u^3*v^6 +
      130804191222022082114637386685386336924*u^4*v^5 +
      172667105144971869689472094206319473980*u^5*v^4 +
      149678706705431128313478203275619990504*u^6*v^3 +
      82320215694395706793161577766799055176*u^7*v^2 +
      26106875216624216901032209861142479746*u^8*v +
      3642499854313345866284506508768261794*u^9) / 309485009821345068724781056 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_5 (w : ℝ) (hl : (281 / 64) ≤ w) (hr : w ≤ (313 / 64)) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 64*w - 281
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 313 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      3642499854313345866284506508768261794*v^9 +
      46133745633211904587617256014458108946*u*v^8 +
      256320805177144476599280346573274014152*u^2*v^7 +
      820793025089853450730773898076768667560*u^3*v^6 +
      1671185839750997776099115835705939781820*u^4*v^5 +
      2245878781486099273592971116526069083644*u^5*v^4 +
      1993945305794200754907697613119171564072*u^6*v^3 +
      1128659261855793213443654912249960786248*u^7*v^2 +
      369869020296501060467882011260061761202*u^8*v +
      53498667322164432308803733761131853570*u^9) / 158456325028528675187087900672 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_6 (w : ℝ) (hl : (313 / 64) ≤ w) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  let u : ℝ := 64*w - 313
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (53498667322164432308803733761131853571 +
      3488093300093088447229737268441403779*u +
      93417112384476848454622302314661548*u^2 +
      1349640318485545655416995034298716*u^3 +
      11652366334163008853355806731578*u^4 +
      62683449891030101052735584490*u^5 +
      212759220372310258552797372*u^6 +
      448600678878826018904780*u^7 +
      546358758528045060955*u^8 +
      298824854232963179*u^9) / 4503599627370496 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT0 (w : ℝ) (hl : (121 / 64) ≤ w) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) (9206+123666*w+(-121664)*w^2+28919*w^3) := by
  rcases le_total w ((257 / 64) : ℝ) with l0 | r0
  · rcases le_total w ((185 / 64) : ℝ) with l1 | r1
    · exact checkT0_0 w hl l1
    · rcases le_total w ((249 / 64) : ℝ) with l2 | r2
      · exact checkT0_1 w r1 l2
      · exact checkT0_2 w r2 l0
  · rcases le_total w ((281 / 64) : ℝ) with l1 | r1
    · rcases le_total w ((265 / 64) : ℝ) with l2 | r2
      · exact checkT0_3 w r0 l2
      · exact checkT0_4 w r2 l1
    · rcases le_total w ((313 / 64) : ℝ) with l2 | r2
      · exact checkT0_5 w r1 l2
      · exact checkT0_6 w r2

private theorem checkT1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) ((9206+123666*w+(-121664)*w^2+28919*w^3)+1000000) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      4578148226534342507*v^9 +
      37756310631341725706859*u*v^8 +
      296827184110493662806888*u^2*v^7 +
      1022828459566379657069348*u^3*v^6 +
      2013550686073535443378158*u^4*v^5 +
      2473865725643657742368734*u^5*v^4 +
      1940956755363578841408287*u^6*v^3 +
      949246149479357752079319*u^7*v^2 +
      264502790987959643594711*u^8*v +
      32146544662474180159007*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) ((9206+123666*w+(-121664)*w^2+28919*w^3)+1000000) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      32146544662474180159007*v^9 +
      314135012936575599267415*u*v^8 +
      1346303925068285397460951*u^2*v^7 +
      3326654759878598671947251*u^3*v^6 +
      5229244894488789690259670*u^4*v^5 +
      5428365275349575653061186*u^5*v^4 +
      3724637502029643556985684*u^6*v^3 +
      1630252676142381338327760*u^7*v^2 +
      413384053740379587221019*u^8*v +
      46310390981858081335435*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) ((9206+123666*w+(-121664)*w^2+28919*w^3)+1000000) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      46310390981858081335435*v^9 +
      420202983933065876816811*u*v^8 +
      1684804117683871655094096*u^2*v^7 +
      3920468684849812068261148*u^3*v^6 +
      5839632190689722285985266*u^4*v^5 +
      5780263306721774409916590*u^5*v^4 +
      3807242548650712577386003*u^6*v^3 +
      1611824416646030486194347*u^7*v^2 +
      398830149678998941479999*u^8*v +
      44061200833897631944619*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_3 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) ((9206+123666*w+(-121664)*w^2+28919*w^3)+1000000) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      44061200833897631944619*v^9 +
      394271465331158433523143*u*v^8 +
      1575354941863306422539499*u^2*v^7 +
      3698449480725041450358935*u^3*v^6 +
      5638077546125884538922054*u^4*v^5 +
      5804278740170240847542542*u^5*v^4 +
      4046196424133636266229996*u^6*v^3 +
      1846081480399271702760216*u^7*v^2 +
      501147933556234599210971*u^8*v +
      61758075186663956515019*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_4 (w : ℝ) (hl : 4 ≤ w) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) ((9206+123666*w+(-121664)*w^2+28919*w^3)+1000000) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (61758075186663956515020 +
      54674743123741009424200*u +
      60188718669297343613132*u^2 +
      31910114766469222445924*u^3 +
      12044478123649973205120*u^4 +
      4383731278521878072700*u^5 +
      1244065756330833550999*u^6 +
      228918784414591578494*u^7 +
      24566350519158434383*u^8 +
      1195299416931852716*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT1 (w : ℝ) (hl : 0 ≤ w) :
    0 < negDisc 37469 ((-211928)+(-43246)*w+21781*w^2) ((-1236)+391676*w+(-115383)*w^2) ((9206+123666*w+(-121664)*w^2+28919*w^3)+1000000) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkT1_0 w hl l1
    · exact checkT1_1 w r1 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · exact checkT1_2 w r0 l1
    · rcases le_total w (4 : ℝ) with l2 | r2
      · exact checkT1_3 w r1 l2
      · exact checkT1_4 w r2

theorem certifiedRow : DirProof (1 / 3) (42066 / 1000000) := by
  refine ⟨37469, -211928, -43246, 21781, -1236, 391676, -115383, 9206, 123666, -121664, 28919, by norm_num, ?_⟩
  intro x y hx hy
  refine cubic_bound (t := (1 / 3)) (z₀ := (11 / 8)) (A := 37469)
    (B := ((-211928)+(-43246)*y+21781*y^2)) (C := ((-1236)+391676*y+(-115383)*y^2))
    (D := (9206+123666*y+(-121664)*y^2+28919*y^3))
    (by norm_num) hx hy (by norm_num) (checkD y hy) (checkT1 y hy) ?_ ?_
  · intro h
    apply checkT0 y
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (11 / 8)) h 2
    rw [Real.sq_sqrt hy, show ((11 / 8) : ℝ)^2 = (121 / 64) by norm_num] at hh
    exact hh
  · intro h
    have hz := Real.sqrt_nonneg y
    have ei := checkE1 _ hz h
    have ej := checkE2 _ hz h
    have ek := checkboundary _ hz h
    rw [Real.sq_sqrt hy] at ei ej ek
    exact ⟨ei, ej, ek⟩

end GL2FixedGap.Rows.D1_3
end
