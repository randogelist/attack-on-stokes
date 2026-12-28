import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cubic

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.D2_5

private theorem checkD_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      2377*v^3 +
      129726*u*v^2 +
      132567*u^2*v +
      34203*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      34203*v^3 +
      72651*u*v^2 +
      9894*u^2*v +
      431*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (33 / 16)) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 16*w - 32
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      1769471*v^3 +
      3106557*u*v^2 +
      1771197*u^2*v +
      463096*u^3) / 4096 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_3 (w : ℝ) (hl : (33 / 16) ≤ w) (hr : w ≤ (17 / 8)) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 16*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 34 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      463096*v^3 +
      1007379*u*v^2 +
      1578921*u^2*v +
      1063623*u^3) / 4096 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_4 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (9 / 4)) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 8*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 18 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      132952*v^3 +
      801843*u*v^2 +
      1725033*u^2*v +
      1085127*u^3) / 512 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_5 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      135640*v^3 +
      789507*u*v^2 +
      1475673*u^2*v +
      850791*u^3) / 64 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_6 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      106348*v^3 +
      588219*u*v^2 +
      1052661*u^2*v +
      599775*u^3) / 8 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_7 (w : ℝ) (hl : 3 ≤ w) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (74972 +
      186666*u +
      141111*u^2 +
      28985*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      ring

private theorem checkD (w : ℝ) (hl : 0 ≤ w) :
    0 < (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  rcases le_total w ((17 / 8) : ℝ) with l0 | r0
  · rcases le_total w (2 : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkD_0 w hl l2
      · exact checkD_1 w r2 l1
    · rcases le_total w ((33 / 16) : ℝ) with l2 | r2
      · exact checkD_2 w r1 l2
      · exact checkD_3 w r2 l0
  · rcases le_total w ((5 / 2) : ℝ) with l1 | r1
    · rcases le_total w ((9 / 4) : ℝ) with l2 | r2
      · exact checkD_4 w r0 l2
      · exact checkD_5 w r2 l1
    · rcases le_total w (3 : ℝ) with l2 | r2
      · exact checkD_6 w r1 l2
      · exact checkD_7 w r2

private theorem checkE1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2) := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1771561 +
      3685482495*v^6 +
      32840155130*u*v^5 +
      363446235121*u^2*v^4 +
      1398149771244*u^3*v^3 +
      2229082373041*u^4*v^2 +
      1455818947754*u^5*v +
      260095750346*u^6) / 527731916800 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE1 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2) := by
  exact checkE1_0 w hl hr

private theorem checkE2_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+2*(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2)+((-187929)+(-24294)*(w^2)+17291*(w^2)^2)*((w+(2 / 5))^2)^2 := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      134205749067775*v^8 +
      1135201514160120*u*v^7 +
      11227265017577444*u^2*v^6 +
      56687569533665224*u^3*v^5 +
      146860956666269626*u^4*v^4 +
      202702403047813064*u^5*v^3 +
      136635423674755236*u^6*v^2 +
      32356064091797688*u^7*v +
      339936711872890*u^8) / 2247715780034560000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE2 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+2*(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2)+((-187929)+(-24294)*(w^2)+17291*(w^2)^2)*((w+(2 / 5))^2)^2 := by
  exact checkE2_0 w hl hr

private theorem checkboundary_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 32)) :
    0 < (2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2)+((-187929)+(-24294)*(w^2)+17291*(w^2)^2)*((w+(2 / 5))^2)^2+29362*((w+(2 / 5))^2)^3 := by
  let u : ℝ := 32*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      50254628103827488767*v^8 +
      283239061616123183096*u*v^7 +
      650619958531744333796*u^2*v^6 +
      761392169779114016712*u^3*v^5 +
      453969769938168053690*u^4*v^4 +
      111483606334995038152*u^5*v^3 +
      4686802376432472036*u^6*v^2 +
      7193923452214392056*u^7*v +
      3835515973076953602*u^8) / 3682657534008623104000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_1 (w : ℝ) (hl : (11 / 32) ≤ w) (hr : w ≤ (11 / 16)) :
    0 < (2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2)+((-187929)+(-24294)*(w^2)+17291*(w^2)^2)*((w+(2 / 5))^2)^2+29362*((w+(2 / 5))^2)^3 := by
  let u : ℝ := 32*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 22 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      3835515973076953602*v^8 +
      54174332117016865576*u*v^7 +
      333549663030049786676*u^2*v^6 +
      1058779608134660907272*u^3*v^5 +
      1901821172400324252890*u^4*v^4 +
      2005557607069465715912*u^5*v^3 +
      1222613545783113151716*u^6*v^2 +
      395435572497048095736*u^7*v +
      52185136372430111487*u^8) / 3682657534008623104000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_2 (w : ℝ) (hl : (11 / 16) ≤ w) (hr : w ≤ (33 / 32)) :
    0 < (2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2)+((-187929)+(-24294)*(w^2)+17291*(w^2)^2)*((w+(2 / 5))^2)^2+29362*((w+(2 / 5))^2)^3 := by
  let u : ℝ := 32*w - 22
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      52185136372430111487*v^8 +
      439526609461833688056*u*v^7 +
      1531250804536612297956*u^2*v^6 +
      2828157947424542009032*u^3*v^5 +
      2928450286640714256090*u^4*v^4 +
      1623496594635234926472*u^5*v^3 +
      390282235598205001396*u^6*v^2 +
      12581930688982615816*u^7*v +
      1652532803434244322*u^8) / 3682657534008623104000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_3 (w : ℝ) (hl : (33 / 32) ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2)+((-187929)+(-24294)*(w^2)+17291*(w^2)^2)*((w+(2 / 5))^2)^2+29362*((w+(2 / 5))^2)^3 := by
  let u : ℝ := 32*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 44 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      1652532803434244322*v^8 +
      13858594165965293336*u*v^7 +
      399218879937083744036*u^2*v^6 +
      2743342750607226817992*u^3*v^5 +
      8438314623111886287290*u^4*v^4 +
      14020195853928476172232*u^5*v^3 +
      13139400332874756603876*u^6*v^2 +
      6567940718181988040696*u^7*v +
      1366809461897298116607*u^8) / 3682657534008623104000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (2378+122595*(w^2)+(-119754)*(w^2)^2+28985*(w^2)^3)+(32737+321308*(w^2)+(-102105)*(w^2)^2)*((w+(2 / 5))^2)+((-187929)+(-24294)*(w^2)+17291*(w^2)^2)*((w+(2 / 5))^2)^2+29362*((w+(2 / 5))^2)^3 := by
  rcases le_total w ((11 / 16) : ℝ) with l0 | r0
  · rcases le_total w ((11 / 32) : ℝ) with l1 | r1
    · exact checkboundary_0 w hl l1
    · exact checkboundary_1 w r1 l0
  · rcases le_total w ((33 / 32) : ℝ) with l1 | r1
    · exact checkboundary_2 w r0 l1
    · exact checkboundary_3 w r1 hr

private theorem checkT0_0 (w : ℝ) (hl : (121 / 64) ≤ w) (hr : w ≤ (185 / 64)) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 64*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 185 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      971284189700443307437477656018165298*v^9 +
      10141654900513201276167708032545664130*u*v^8 +
      42529402934960863671447853315949585672*u^2*v^7 +
      96380758724129106899086238708242599272*u^3*v^6 +
      132055938820753021927849572592941196956*u^4*v^5 +
      115025595959883812457941532764498753820*u^5*v^4 +
      64825581188716791334350070282076844648*u^6*v^3 +
      23318787303159305919910049392146850824*u^7*v^2 +
      4963296827626426872758411073204204994*u^8*v +
      481406388045850342543088989921016562*u^9) / 81129638414606681695789005144064 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_1 (w : ℝ) (hl : (185 / 64) ≤ w) (hr : w ≤ (217 / 64)) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 64*w - 185
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 217 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      481406388045850342543088989921016562*v^9 +
      4017337824805766187952495827331621090*u*v^8 +
      15043833291745142989417254092413824264*u^2*v^7 +
      33243479962969704742045900705801615848*u^3*v^6 +
      47759045492805096980418018203250464796*u^4*v^5 +
      46123009941633964017597453584586965340*u^5*v^4 +
      29778431872648056544495638960206417000*u^6*v^3 +
      12302742189659904362375839102135389320*u^7*v^2 +
      2927224376539688428303348315493832066*u^8*v +
      303376774812100916185747687068957010*u^9) / 158456325028528675187087900672 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_2 (w : ℝ) (hl : (217 / 64) ≤ w) (hr : w ≤ (233 / 64)) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 64*w - 217
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 233 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      303376774812100916185747687068957010*v^9 +
      2631974271693518154355919617684003602*u*v^8 +
      10085858047957019731819432535156372744*u^2*v^7 +
      22372142062006666130278620119073197096*u^3*v^6 +
      31601851030248994856424236487722575068*u^4*v^5 +
      29422407695928087984907444102591517052*u^5*v^4 +
      18016212370218362610424075141196424552*u^6*v^3 +
      6979895649609294076154547040014644424*u^7*v^2 +
      1548779756516819012166442992995529058*u^8*v +
      149658310812796415973755699826572418*u^9) / 309485009821345068724781056 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_3 (w : ℝ) (hl : (233 / 64) ≤ w) (hr : w ≤ (249 / 64)) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 64*w - 233
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 249 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      149658310812796415973755699826572418*v^9 +
      1145069838113516475361159603882774466*u*v^8 +
      3750216302382873781712279927112607688*u^2*v^7 +
      6809378860627216627461798486966007784*u^3*v^6 +
      7396917499551096209325523757837530748*u^4*v^5 +
      4809247504890325270245696816255005468*u^5*v^4 +
      1750981454858754126521610957391474984*u^6*v^3 +
      306265504618946967144139036819163016*u^7*v^2 +
      30382912723035038351745895984123410*u^8*v +
      8194782375615866322474029279434674*u^9) / 309485009821345068724781056 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_4 (w : ℝ) (hl : (249 / 64) ≤ w) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  let u : ℝ := 64*w - 249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (8194782375615866322474029279434675 +
      2710633041094234909407522970674291*u +
      1399274876393897843512644230491500*u^2 +
      56278623237457602716380779360284*u^3 +
      1007596429036313325148137805274*u^4 +
      9183456799992147572686406666*u^5 +
      45662097687508798799934588*u^6 +
      129321549892698004381836*u^7 +
      205881201384872195979*u^8 +
      149842026216361435*u^9) / 4503599627370496 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT0 (w : ℝ) (hl : (121 / 64) ≤ w) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) (2378+122595*w+(-119754)*w^2+28985*w^3) := by
  rcases le_total w ((217 / 64) : ℝ) with l0 | r0
  · rcases le_total w ((185 / 64) : ℝ) with l1 | r1
    · exact checkT0_0 w hl l1
    · exact checkT0_1 w r1 l0
  · rcases le_total w ((233 / 64) : ℝ) with l1 | r1
    · exact checkT0_2 w r0 l1
    · rcases le_total w ((249 / 64) : ℝ) with l2 | r2
      · exact checkT0_3 w r1 l2
      · exact checkT0_4 w r2

private theorem checkT1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) ((2378+122595*w+(-119754)*w^2+28985*w^3)+1000000) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      2106186065415164742*v^9 +
      24342569801181023031042*u*v^8 +
      192155572005320252983128*u^2*v^7 +
      663273937252673687695784*u^3*v^6 +
      1305782925844523384031830*u^4*v^5 +
      1602385467261488064858318*u^5*v^4 +
      1254519991601465784341068*u^6*v^3 +
      611770652628509390647532*u^7*v^2 +
      169876672815906195993207*u^8*v +
      20565240877533731727039*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) ((2378+122595*w+(-119754)*w^2+28985*w^3)+1000000) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      20565240877533731727039*v^9 +
      200297662979700975093495*u*v^8 +
      855138573938867623449836*u^2*v^7 +
      2103923659518839454055404*u^3*v^6 +
      3291656576420714823912078*u^4*v^5 +
      3399832651066106396425638*u^5*v^4 +
      2320533308204181022555624*u^6*v^3 +
      1010248071739260696747048*u^7*v^2 +
      254807291146830781757986*u^8*v +
      28399544652325326526718*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) ((2378+122595*w+(-119754)*w^2+28985*w^3)+1000000) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      28399544652325326526718*v^9 +
      256384512595025095722938*u*v^8 +
      1022865843324815208466664*u^2*v^7 +
      2369017094063040600963112*u^3*v^6 +
      3514086564021500702795942*u^4*v^5 +
      3466929482707723862962958*u^5*v^4 +
      2278854267894597786556396*u^6*v^3 +
      964403896939611566515884*u^7*v^2 +
      239054629864808888201847*u^8*v +
      26526462820751651828415*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_3 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) ((2378+122595*w+(-119754)*w^2+28985*w^3)+1000000) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      26526462820751651828415*v^9 +
      238421700908720844709623*u*v^8 +
      959340465290907218578092*u^2*v^7 +
      2274464759946478694753996*u^3*v^6 +
      3511480478100870183277646*u^4*v^5 +
      3670555977155814743998038*u^5*v^4 +
      2603370719870173468834792*u^6*v^3 +
      1209956210156908460011544*u^7*v^2 +
      334670586612849095244954*u^8*v +
      41990663895733739736438*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_4 (w : ℝ) (hl : 4 ≤ w) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) ((2378+122595*w+(-119754)*w^2+28985*w^3)+1000000) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (41990663895733739736439 +
      43245388448754562382988*u +
      44255417500530328563680*u^2 +
      22762093310045222248096*u^3 +
      8682871772753464305474*u^4 +
      3088553080412144239112*u^5 +
      818494111556929475360*u^6 +
      137807830570797372000*u^7 +
      13457578064781435399*u^8 +
      599368104865445740*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT1 (w : ℝ) (hl : 0 ≤ w) :
    0 < negDisc 29362 ((-187929)+(-24294)*w+17291*w^2) (32737+321308*w+(-102105)*w^2) ((2378+122595*w+(-119754)*w^2+28985*w^3)+1000000) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkT1_0 w hl l1
    · exact checkT1_1 w r1 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · exact checkT1_2 w r0 l1
    · rcases le_total w (4 : ℝ) with l2 | r2
      · exact checkT1_3 w r1 l2
      · exact checkT1_4 w r2

theorem certifiedRow : DirProof (2 / 5) (28247 / 1000000) := by
  refine ⟨29362, -187929, -24294, 17291, 32737, 321308, -102105, 2378, 122595, -119754, 28985, by norm_num, ?_⟩
  intro x y hx hy
  refine cubic_bound (t := (2 / 5)) (z₀ := (11 / 8)) (A := 29362)
    (B := ((-187929)+(-24294)*y+17291*y^2)) (C := (32737+321308*y+(-102105)*y^2))
    (D := (2378+122595*y+(-119754)*y^2+28985*y^3))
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

end GL2FixedGap.Rows.D2_5
end
