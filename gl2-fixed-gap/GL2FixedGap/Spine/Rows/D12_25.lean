import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cubic

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.D12_25

private theorem checkD_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      99*v^3 +
      112591*u*v^2 +
      115202*u^2*v +
      29493*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      29493*v^3 +
      61756*u*v^2 +
      5699*u^2*v +
      219*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (17 / 8)) :
    0 < (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 8*w - 16
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 17 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      112639*v^3 +
      15229*u*v^2 +
      100661*u^2*v +
      224854*u^3) / 512 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_3 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (9 / 4)) :
    0 < (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 8*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 18 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      224854*v^3 +
      1248463*u*v^2 +
      2310833*u^2*v +
      1314007*u^3) / 512 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_4 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    0 < (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      164250*v^3 +
      900547*u*v^2 +
      1592753*u^2*v +
      883239*u^3) / 64 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_5 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    0 < (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      110404*v^3 +
      595453*u*v^2 +
      1042073*u^2*v +
      583807*u^3) / 8 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_6 (w : ℝ) (hl : 3 ≤ w) :
    0 < (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (72976 +
      177337*u +
      131364*u^2 +
      26783*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      ring

private theorem checkD (w : ℝ) (hl : 0 ≤ w) :
    0 < (100+112294*w+(-109683)*w^2+26783*w^3) := by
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
    0 < 3*(100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2) := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1771561 +
      1574804914175*v^6 +
      18189549305850*u*v^5 +
      200166462922737*u^2*v^4 +
      741755299565548*u^3*v^3 +
      1110303921077233*u^4*v^2 +
      653945456293370*u^5*v +
      104065103628748*u^6) / 290252554240000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE1 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2) := by
  exact checkE1_0 w hl hr

private theorem checkE2_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+2*(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2)+((-133324)+(-6433)*(w^2)+11505*(w^2)^2)*((w+(12 / 25))^2)^2 := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      7057810302959615*v^8 +
      71716354054422520*u*v^7 +
      683058572708806628*u^2*v^6 +
      3252046230880518088*u^3*v^5 +
      7904199091306065850*u^4*v^4 +
      10180944903220453320*u^5*v^3 +
      6431421731410850020*u^6*v^2 +
      1451664260107572088*u^7*v +
      18212629391705778*u^8) / 127711123865600000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE2 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+2*(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2)+((-133324)+(-6433)*(w^2)+11505*(w^2)^2)*((w+(12 / 25))^2)^2 := by
  exact checkE2_0 w hl hr

private theorem checkboundary_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 32)) :
    0 < (100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2)+((-133324)+(-6433)*(w^2)+11505*(w^2)^2)*((w+(12 / 25))^2)^2+17051*((w+(12 / 25))^2)^3 := by
  let u : ℝ := 32*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      682630733828074749558783*v^8 +
      3839584556198834493980664*u*v^7 +
      8816236247739007345098724*u^2*v^6 +
      10424652006828627464290248*u^3*v^5 +
      6531029836464116601978810*u^4*v^4 +
      2001197771036564072955848*u^5*v^3 +
      326916477305646459364324*u^6*v^2 +
      135833415417055395523064*u^7*v +
      45056553491381046139808*u^8) / 57541523968884736000000000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_1 (w : ℝ) (hl : (11 / 32) ≤ w) (hr : w ≤ (11 / 16)) :
    0 < (100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2)+((-133324)+(-6433)*(w^2)+11505*(w^2)^2)*((w+(12 / 25))^2)^2+17051*((w+(12 / 25))^2)^3 := by
  let u : ℝ := 32*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 22 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      45056553491381046139808*v^8 +
      585071440445041342713864*u*v^7 +
      3471582652501548089699924*u^2*v^6 +
      10697129025737248886112648*u^3*v^5 +
      18564024358008524364406810*u^4*v^4 +
      18756943435328989121218248*u^5*v^3 +
      10838461848629674308855524*u^6*v^2 +
      3279173747757764992566264*u^7*v +
      399794335985061308899583*u^8) / 57541523968884736000000000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_2 (w : ℝ) (hl : (11 / 16) ≤ w) (hr : w ≤ (55 / 64)) :
    0 < (100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2)+((-133324)+(-6433)*(w^2)+11505*(w^2)^2)*((w+(12 / 25))^2)^2+17051*((w+(12 / 25))^2)^3 := by
  let u : ℝ := 64*w - 44
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 55 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      102347350012175695078293503*v^8 +
      808433960433114421891039224*u*v^7 +
      2734335092092931795690176484*u^2*v^6 +
      5153938160742408444778471368*u^3*v^5 +
      5894670652756630763634337210*u^4*v^4 +
      4165275212337845495514228168*u^5*v^3 +
      1763958026475002106063333284*u^6*v^2 +
      406859846050323220571606424*u^7*v +
      39196660326298367064595328*u^8) / 14730630136034492416000000000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_3 (w : ℝ) (hl : (55 / 64) ≤ w) (hr : w ≤ (33 / 32)) :
    0 < (100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2)+((-133324)+(-6433)*(w^2)+11505*(w^2)^2)*((w+(12 / 25))^2)^2+17051*((w+(12 / 25))^2)^3 := by
  let u : ℝ := 64*w - 55
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 66 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      39196660326298367064595328*v^8 +
      220286719170450652461918824*u*v^7 +
      457946138315894129295520084*u^2*v^6 +
      386097863316697694169538568*u^3*v^5 +
      58902789241971524589021210*u^4*v^4 +
      24604320342825073515655368*u^5*v^3 +
      241309919679954823940486884*u^6*v^2 +
      233202606999385640914476024*u^7*v +
      66836604364587360947355903*u^8) / 14730630136034492416000000000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_4 (w : ℝ) (hl : (33 / 32) ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2)+((-133324)+(-6433)*(w^2)+11505*(w^2)^2)*((w+(12 / 25))^2)^2+17051*((w+(12 / 25))^2)^3 := by
  let u : ℝ := 32*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 44 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      261080485799169378700608*v^8 +
      4444036291997364769170264*u*v^7 +
      31302947205553270844092324*u^2*v^6 +
      117515000030087750868437448*u^3*v^5 +
      259796493485467248994362810*u^4*v^4 +
      350477540144456238571823048*u^5*v^3 +
      284485222970223951719677924*u^6*v^2 +
      127964685757107655678492664*u^7*v +
      24556120175952513726480383*u^8) / 57541523968884736000000000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (100+112294*(w^2)+(-109683)*(w^2)^2+26783*(w^2)^3)+(40416+223753*(w^2)+(-78344)*(w^2)^2)*((w+(12 / 25))^2)+((-133324)+(-6433)*(w^2)+11505*(w^2)^2)*((w+(12 / 25))^2)^2+17051*((w+(12 / 25))^2)^3 := by
  rcases le_total w ((11 / 16) : ℝ) with l0 | r0
  · rcases le_total w ((11 / 32) : ℝ) with l1 | r1
    · exact checkboundary_0 w hl l1
    · exact checkboundary_1 w r1 l0
  · rcases le_total w ((55 / 64) : ℝ) with l1 | r1
    · exact checkboundary_2 w r0 l1
    · rcases le_total w ((33 / 32) : ℝ) with l2 | r2
      · exact checkboundary_3 w r1 l2
      · exact checkboundary_4 w r2 hr

private theorem checkT0_0 (w : ℝ) (hl : (121 / 64) ≤ w) (hr : w ≤ (185 / 64)) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 64*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 185 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      253233323075097040469801217716049174*v^9 +
      2418638665417384905712820182383730566*u*v^8 +
      9292540530411416382843867003376813336*u^2*v^7 +
      19149382305348780641648211393459903544*u^3*v^6 +
      23599876292519225254416999107463938772*u^4*v^5 +
      18368714195346119817223782434902399828*u^5*v^4 +
      9360684838078515147188349594667355448*u^6*v^3 +
      3182354434588310740225358930345355288*u^7*v^2 +
      681251090749051258609614975124949958*u^8*v +
      69231222883190102331932707904501462*u^9) / 81129638414606681695789005144064 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_1 (w : ℝ) (hl : (185 / 64) ≤ w) (hr : w ≤ (217 / 64)) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 64*w - 185
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 217 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      69231222883190102331932707904501462*v^9 +
      593995963548540752176284069148294758*u*v^8 +
      2315811117691168422285199222101257496*u^2*v^7 +
      5351237114823780664593074467313379000*u^3*v^6 +
      7991474173774766153274606378161233492*u^4*v^5 +
      7893475683544393547783608530434353812*u^5*v^4 +
      5083101178651112647414986678024240952*u^6*v^3 +
      2027729611512378483580627278723432088*u^7*v^2 +
      448362927032165301428168301207159942*u^8*v +
      41543681659462462045856507698165686*u^9) / 158456325028528675187087900672 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_2 (w : ℝ) (hl : (217 / 64) ≤ w) (hr : w ≤ (233 / 64)) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 64*w - 217
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 233 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      41543681659462462045856507698165686*v^9 +
      336658238886660586904978703321656790*u*v^8 +
      1181793055101562238040524135989318936*u^2*v^7 +
      2341604131833005433485291716300412920*u^3*v^6 +
      2856788774218990698229590634186240020*u^4*v^5 +
      2192597925554156264639668228017655348*u^5*v^4 +
      1035177339994563773099421207721120824*u^6*v^3 +
      280574260997482088508854837171416536*u^7*v^2 +
      38510736150891483596175067395890406*u^8*v +
      2379032657010330854501719675530278*u^9) / 309485009821345068724781056 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_3 (w : ℝ) (hl : (233 / 64) ≤ w) (hr : w ≤ (249 / 64)) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 64*w - 233
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 249 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      2379032657010330854501719675530278*v^9 +
      4311851675294471784855886763654598*u*v^8 +
      6983185192705994018301392113530072*u^2*v^7 +
      178369810581281637478094586295332024*u^3*v^6 +
      882027810341328773779456730273333044*u^4*v^5 +
      1979578345010922722316031839060520276*u^5*v^4 +
      2462863101397096371742135546345801976*u^6*v^3 +
      1767420291691918683822073400286653848*u^7*v^2 +
      688845940955929967559728991791477974*u^8*v +
      113418774387497971934796319289448598*u^9) / 309485009821345068724781056 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_4 (w : ℝ) (hl : (249 / 64) ≤ w) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) (100+112294*w+(-109683)*w^2+26783*w^3) := by
  let u : ℝ := 64*w - 249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (113418774387497971934796319289448599 +
      20745189283221986240839867613347463*u +
      1327065007790648175769175626464764*u^2 +
      36271885310089102993861646927020*u^3 +
      512981284352159615574228777362*u^4 +
      3983792194023065609498104994*u^5 +
      17556882987721182615245516*u^6 +
      44593103707511020169820*u^7 +
      63335504493648629775*u^8 +
      40786749004935375*u^9) / 4503599627370496 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT0 (w : ℝ) (hl : (121 / 64) ≤ w) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) (100+112294*w+(-109683)*w^2+26783*w^3) := by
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
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) ((100+112294*w+(-109683)*w^2+26783*w^3)+1000000) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      456715694060673327*v^9 +
      8503261909363480443863*u*v^8 +
      67193291882746951262328*u^2*v^7 +
      231765055289788310316292*u^3*v^6 +
      455390525687796522274302*u^4*v^5 +
      557255134809579656528142*u^5*v^4 +
      434754119750168169218864*u^6*v^3 +
      211154460169796749967356*u^7*v^2 +
      58371991056585856849995*u^8*v +
      7032636061459382764663*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) ((100+112294*w+(-109683)*w^2+26783*w^3)+1000000) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      7032636061459382764663*v^9 +
      68215458049683032913939*u*v^8 +
      289902196114574158478908*u^2*v^7 +
      709676757590075580978216*u^3*v^6 +
      1104322658622140407922526*u^4*v^5 +
      1134121101369071515861774*u^5*v^4 +
      769528270233661567585924*u^6*v^3 +
      333022699981274568215472*u^7*v^2 +
      83506528307875179406023*u^8*v +
      9256435496602017930143*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) ((100+112294*w+(-109683)*w^2+26783*w^3)+1000000) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      9256435496602017930143*v^9 +
      83109310630961143336551*u*v^8 +
      329844958565962279659696*u^2*v^7 +
      760383012738718343012204*u^3*v^6 +
      1123737936213784208200318*u^4*v^5 +
      1106184353284895155462750*u^5*v^4 +
      727026797523847235841000*u^6*v^3 +
      308528223987741552872836*u^7*v^2 +
      76974901944372769473955*u^8*v +
      8636292249248336162271*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_3 (w : ℝ) (hl : 3 ≤ w) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) ((100+112294*w+(-109683)*w^2+26783*w^3)+1000000) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (8636292249248336162272 +
      751728298862255986484*u +
      3635529405699498922952*u^2 +
      2822064884766326628876*u^3 +
      694586404799616650972*u^4 +
      199394223133875316988*u^5 +
      80729878527845656976*u^6 +
      20002631805684088080*u^7 +
      2650743890882298900*u^8 +
      163146996019741500*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT1 (w : ℝ) (hl : 0 ≤ w) :
    0 < negDisc 17051 ((-133324)+(-6433)*w+11505*w^2) (40416+223753*w+(-78344)*w^2) ((100+112294*w+(-109683)*w^2+26783*w^3)+1000000) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkT1_0 w hl l1
    · exact checkT1_1 w r1 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · exact checkT1_2 w r0 l1
    · exact checkT1_3 w r1

theorem certifiedRow : DirProof (12 / 25) (13815 / 1000000) := by
  refine ⟨17051, -133324, -6433, 11505, 40416, 223753, -78344, 100, 112294, -109683, 26783, by norm_num, ?_⟩
  intro x y hx hy
  refine cubic_bound (t := (12 / 25)) (z₀ := (11 / 8)) (A := 17051)
    (B := ((-133324)+(-6433)*y+11505*y^2)) (C := (40416+223753*y+(-78344)*y^2))
    (D := (100+112294*y+(-109683)*y^2+26783*y^3))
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

end GL2FixedGap.Rows.D12_25
end
