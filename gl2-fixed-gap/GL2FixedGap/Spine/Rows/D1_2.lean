import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cubic

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.D1_2

private theorem checkD_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      99*v^3 +
      105418*u*v^2 +
      107691*u^2*v +
      27528*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      27528*v^3 +
      57477*u*v^2 +
      4990*u^2*v +
      197*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (17 / 8)) :
    0 < (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 8*w - 16
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 17 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      25343*v^3 +
      5645*u*v^2 +
      31437*u^2*v +
      57424*u^3) / 128 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_3 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (9 / 4)) :
    0 < (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 8*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 18 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      57424*v^3 +
      313107*u*v^2 +
      568985*u^2*v +
      319591*u^3) / 128 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_4 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    0 < (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      39948*v^3 +
      217291*u*v^2 +
      381693*u^2*v +
      210639*u^3) / 16 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_5 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    0 < (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      26329*v^3 +
      141543*u*v^2 +
      247010*u^2*v +
      138085*u^3) / 2 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_6 (w : ℝ) (hl : 3 ≤ w) :
    0 < (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (69043 +
      167245*u +
      123556*u^2 +
      25156*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      ring

private theorem checkD (w : ℝ) (hl : 0 ≤ w) :
    0 < (100+105121*w+(-102848)*w^2+25156*w^3) := by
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
    0 < 3*(100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2) := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1771561 +
      2582577151*v^6 +
      29267099642*u*v^5 +
      307030736881*u^2*v^4 +
      1120197701612*u^3*v^3 +
      1649808971041*u^4*v^2 +
      945978752994*u^5*v +
      145515064574*u^6) / 464404086784 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE1 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2) := by
  exact checkE1_0 w hl hr

private theorem checkE2_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+2*(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2)+((-116057)+(-2851)*(w^2)+9840*(w^2)^2)*((w+(1 / 2))^2)^2 := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      12740132863*v^8 +
      128429129720*u*v^7 +
      1167084073956*u^2*v^6 +
      5447091299272*u^3*v^5 +
      13059885314746*u^4*v^4 +
      16602075533512*u^5*v^3 +
      10377410380192*u^6*v^2 +
      2349854283712*u^7*v +
      42161056274*u^8) / 224771578003456 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE2 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+2*(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2)+((-116057)+(-2851)*(w^2)+9840*(w^2)^2)*((w+(1 / 2))^2)^2 := by
  exact checkE2_0 w hl hr

private theorem checkboundary_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 32)) :
    0 < (100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2)+((-116057)+(-2851)*(w^2)+9840*(w^2)^2)*((w+(1 / 2))^2)^2+13832*((w+(1 / 2))^2)^3 := by
  let u : ℝ := 32*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      179654187024383*v^8 +
      1030268165029880*u*v^7 +
      2432130680356836*u^2*v^6 +
      3007583458688968*u^3*v^5 +
      2046343361347514*u^4*v^4 +
      743705738147784*u^5*v^3 +
      150067402124516*u^6*v^2 +
      35381179928376*u^7*v +
      8874741653574*u^8) / 14730630136034492416 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_1 (w : ℝ) (hl : (11 / 32) ≤ w) (hr : w ≤ (11 / 16)) :
    0 < (100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2)+((-116057)+(-2851)*(w^2)+9840*(w^2)^2)*((w+(1 / 2))^2)^2+13832*((w+(1 / 2))^2)^3 := by
  let u : ℝ := 32*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 22 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      8874741653574*v^8 +
      106614686528808*u*v^7 +
      648701948327540*u^2*v^6 +
      2060968234163976*u^3*v^5 +
      3646310379398234*u^4*v^4 +
      3715794529416392*u^5*v^3 +
      2145972189960420*u^6*v^2 +
      643689616681976*u^7*v +
      77339638163199*u^8) / 14730630136034492416 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_2 (w : ℝ) (hl : (11 / 16) ≤ w) (hr : w ≤ (55 / 64)) :
    0 < (100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2)+((-116057)+(-2851)*(w^2)+9840*(w^2)^2)*((w+(1 / 2))^2)^2+13832*((w+(1 / 2))^2)^3 := by
  let u : ℝ := 64*w - 44
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 55 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      19798947369779199*v^8 +
      155195097502056440*u*v^7 +
      519557059632971748*u^2*v^6 +
      966140807671521224*u^3*v^5 +
      1085515179258898874*u^4*v^4 +
      749407712649425352*u^5*v^3 +
      308004065787748388*u^6*v^2 +
      68515679159758296*u^7*v +
      6384176764074918*u^8) / 3771041314824830058496 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_3 (w : ℝ) (hl : (55 / 64) ≤ w) (hr : w ≤ (33 / 32)) :
    0 < (100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2)+((-116057)+(-2851)*(w^2)+9840*(w^2)^2)*((w+(1 / 2))^2)^2+13832*((w+(1 / 2))^2)^3 := by
  let u : ℝ := 64*w - 55
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 66 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      6384176764074918*v^8 +
      33631149065440392*u*v^7 +
      63812355127523060*u^2*v^6 +
      51435217689421704*u^3*v^5 +
      37569811061133914*u^4*v^4 +
      93987078220005064*u^5*v^3 +
      141343658787680484*u^6*v^2 +
      92365547391001592*u^7*v +
      22309122456168191*u^8) / 3771041314824830058496 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_4 (w : ℝ) (hl : (33 / 32) ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2)+((-116057)+(-2851)*(w^2)+9840*(w^2)^2)*((w+(1 / 2))^2)^2+13832*((w+(1 / 2))^2)^3 := by
  let u : ℝ := 32*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 44 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      87145009594406*v^8 +
      1369874391273560*u*v^7 +
      9015314467511844*u^2*v^6 +
      32195558776877512*u^3*v^5 +
      68633137083615674*u^4*v^4 +
      90113156629766088*u^5*v^3 +
      71640970492526564*u^6*v^2 +
      31701082640875512*u^7*v +
      6003237216255999*u^8) / 14730630136034492416 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (100+105121*(w^2)+(-102848)*(w^2)^2+25156*(w^2)^3)+(38207+195304*(w^2)+(-70109)*(w^2)^2)*((w+(1 / 2))^2)+((-116057)+(-2851)*(w^2)+9840*(w^2)^2)*((w+(1 / 2))^2)^2+13832*((w+(1 / 2))^2)^3 := by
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
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 64*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 185 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      34491317594182202887922986425610*v^9 +
      324366028272491055455573986775130*u*v^8 +
      1220334400538331131137620186180968*u^2*v^7 +
      2446036772488619371722064359848776*u^3*v^6 +
      2909975439977937320684977444319980*u^4*v^5 +
      2174498623936631583415392510250220*u^5*v^4 +
      1069542303327783040814110710705992*u^6*v^3 +
      360125923935215651153342814030184*u^7*v^2 +
      78876197668972362133344769351002*u^8*v +
      8297721660140088883469668575242*u^9) / 19807040628566084398385987584 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_1 (w : ℝ) (hl : (185 / 64) ≤ w) (hr : w ≤ (217 / 64)) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 64*w - 185
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 217 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      8297721660140088883469668575242*v^9 +
      72581143577405018860168141090266*u*v^8 +
      288889749441316939549310241996136*u^2*v^7 +
      679441626491053995439051854515528*u^3*v^6 +
      1025767073480989407238583611840748*u^4*v^5 +
      1014684127990486387454981054350828*u^5*v^4 +
      646989748552286280759183726405448*u^6*v^3 +
      252139980321686334167129184283496*u^7*v^2 +
      53609652897356417491864578794586*u^8*v +
      4707273532679842713917271580042*u^9) / 38685626227668133590597632 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_2 (w : ℝ) (hl : (217 / 64) ≤ w) (hr : w ≤ (233 / 64)) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 64*w - 217
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 233 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      4707273532679842713917271580042*v^9 +
      36743366242499667891950876933274*u*v^8 +
      122666233843350338417893821286760*u^2*v^7 +
      226801710023399100495628403855944*u^3*v^6 +
      250497714285976373869845026070508*u^4*v^5 +
      165116540355993166433758367469164*u^5*v^4 +
      60447401211966264586269106679624*u^6*v^3 +
      10234198461592035015706012381288*u^7*v^2 +
      831907788219570626279909897178*u^8*v +
      254715980820182964491232058442*u^9) / 75557863725914323419136 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_3 (w : ℝ) (hl : (233 / 64) ≤ w) (hr : w ≤ (249 / 64)) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 64*w - 233
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 249 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      254715980820182964491232058442*v^9 +
      3752979866543722734562267154778*u*v^8 +
      33602775088185251881964870442088*u^2*v^7 +
      160826844080893267628373101447496*u^3*v^6 +
      440233124797250148558758323225196*u^4*v^5 +
      734677297662807831084424289403116*u^5*v^4 +
      765622910952085096690777769281096*u^6*v^3 +
      488479670360941174312118880363368*u^7*v^2 +
      175107245246666986383340993603738*u^8*v +
      27083980495933433307184407425802*u^9) / 75557863725914323419136 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_4 (w : ℝ) (hl : (249 / 64) ≤ w) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) (100+105121*w+(-102848)*w^2+25156*w^3) := by
  let u : ℝ := 64*w - 249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (27083980495933433307184407425803 +
      4290536201045869586332417076780*u +
      244707055629722196500115620556*u^2 +
      6295477618709937149413280304*u^3 +
      85277072209522563665677722*u^4 +
      641381348969657227729016*u^5 +
      2753314749438266908092*u^6 +
      6814466745261150480*u^7 +
      9397518409365075*u^8 +
      5851496281500*u^9) / 1099511627776 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT0 (w : ℝ) (hl : (121 / 64) ≤ w) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) (100+105121*w+(-102848)*w^2+25156*w^3) := by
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
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) ((100+105121*w+(-102848)*w^2+25156*w^3)+1000000) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      910587499498473502*v^9 +
      5608679615784994167044*u*v^8 +
      44283285764088054313825*u^2*v^7 +
      152626598848427172799159*u^3*v^6 +
      299641324086572867211778*u^4*v^5 +
      366334092874163418657754*u^5*v^4 +
      285528595942619742979684*u^6*v^3 +
      138538863117762966302408*u^7*v^2 +
      38258572636889251946103*u^8*v +
      4604550432445939094527*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) ((100+105121*w+(-102848)*w^2+25156*w^3)+1000000) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      4604550432445939094527*v^9 +
      44623335147137651755383*u*v^8 +
      189456963199750164776648*u^2*v^7 +
      463313242978136638812636*u^3*v^6 +
      720188573939444015016106*u^4*v^5 +
      738811511377571554756466*u^5*v^4 +
      500748675774312318774711*u^6*v^3 +
      216471175495122562276633*u^7*v^2 +
      54225853858968524705268*u^8*v +
      6005448077867630862142*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) ((100+105121*w+(-102848)*w^2+25156*w^3)+1000000) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      6005448077867630862142*v^9 +
      53872211542648830813288*u*v^8 +
      213642036964565011140793*u^2*v^7 +
      492213257279976725467559*u^3*v^6 +
      727206939839363710815314*u^4*v^5 +
      715945459929389809779518*u^5*v^4 +
      470894011288897822938284*u^6*v^3 +
      200140004757989773106720*u^7*v^2 +
      50059835199487461770119*u^8*v +
      5637433731091574455567*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_3 (w : ℝ) (hl : 3 ≤ w) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) ((100+105121*w+(-102848)*w^2+25156*w^3)+1000000) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (5637433731091574455568 +
      677068380336708329984*u +
      2608937481386759346180*u^2 +
      1955069843073913513052*u^3 +
      487371060028629665712*u^4 +
      138543157176110236328*u^5 +
      53700208499975111967*u^6 +
      12854451046640169120*u^7 +
      1637299409140627200*u^8 +
      95870915076096000*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT1 (w : ℝ) (hl : 0 ≤ w) :
    0 < negDisc 13832 ((-116057)+(-2851)*w+9840*w^2) (38207+195304*w+(-70109)*w^2) ((100+105121*w+(-102848)*w^2+25156*w^3)+1000000) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkT1_0 w hl l1
    · exact checkT1_1 w r1 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · exact checkT1_2 w r0 l1
    · exact checkT1_3 w r1

theorem certifiedRow : DirProof (1 / 2) (10698 / 1000000) := by
  refine ⟨13832, -116057, -2851, 9840, 38207, 195304, -70109, 100, 105121, -102848, 25156, by norm_num, ?_⟩
  intro x y hx hy
  refine cubic_bound (t := (1 / 2)) (z₀ := (11 / 8)) (A := 13832)
    (B := ((-116057)+(-2851)*y+9840*y^2)) (C := (38207+195304*y+(-70109)*y^2))
    (D := (100+105121*y+(-102848)*y^2+25156*y^3))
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

end GL2FixedGap.Rows.D1_2
end
