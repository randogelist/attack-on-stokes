import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cubic

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.D5_8

private theorem checkD_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      19*v^3 +
      3477*u*v^2 +
      3493*u^2*v +
      882*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      882*v^3 +
      1799*u*v^2 +
      89*u^2*v +
      19*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      19*v^3 +
      25*u*v^2 +
      1671*u^2*v +
      2512*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_3 (w : ℝ) (hl : 3 ≤ w) :
    0 < (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (2513 +
      5865*u +
      4219*u^2 +
      847*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      ring

private theorem checkD (w : ℝ) (hl : 0 ≤ w) :
    0 < (20+3420*w+(-3404)*w^2+847*w^3) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkD_0 w hl l1
    · exact checkD_1 w r1 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · exact checkD_2 w r0 l1
    · exact checkD_3 w r1

private theorem checkE1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(20+3420*(w^2)+(-3404)*(w^2)^2+847*(w^2)^3)+(1184+3856*(w^2)+(-1709)*(w^2)^2)*((w+(5 / 8))^2) := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1771561 +
      12451839*v^6 +
      123207674*u*v^5 +
      1012747249*u^2*v^4 +
      3366557676*u^3*v^3 +
      4470192210*u^4*v^2 +
      2100158362*u^5*v +
      228526846*u^6) / 42218553344 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE1 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(20+3420*(w^2)+(-3404)*(w^2)^2+847*(w^2)^3)+(1184+3856*(w^2)+(-1709)*(w^2)^2)*((w+(5 / 8))^2) := by
  exact checkE1_0 w hl hr

private theorem checkE2_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(20+3420*(w^2)+(-3404)*(w^2)^2+847*(w^2)^3)+2*(1184+3856*(w^2)+(-1709)*(w^2)^2)*((w+(5 / 8))^2)+((-2246)+624*(w^2)+118*(w^2)^2)*((w+(5 / 8))^2)^2 := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      5387898879*v^8 +
      51945881592*u*v^7 +
      378837392868*u^2*v^6 +
      1584945478600*u^3*v^5 +
      3545169984917*u^4*v^4 +
      4284506682632*u^5*v^3 +
      2690732133188*u^6*v^2 +
      759398004024*u^7*v +
      73315810975*u^8) / 1798172624027648 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE2 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(20+3420*(w^2)+(-3404)*(w^2)^2+847*(w^2)^3)+2*(1184+3856*(w^2)+(-1709)*(w^2)^2)*((w+(5 / 8))^2)+((-2246)+624*(w^2)+118*(w^2)^2)*((w+(5 / 8))^2)^2 := by
  exact checkE2_0 w hl hr

private theorem checkboundary_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 16)) :
    0 < (20+3420*(w^2)+(-3404)*(w^2)^2+847*(w^2)^3)+(1184+3856*(w^2)+(-1709)*(w^2)^2)*((w+(5 / 8))^2)+((-2246)+624*(w^2)+118*(w^2)^2)*((w+(5 / 8))^2)^2+48*((w+(5 / 8))^2)^3 := by
  let u : ℝ := 16*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      306335580159*v^8 +
      1438034821112*u*v^7 +
      2555904786404*u^2*v^6 +
      2325509046216*u^3*v^5 +
      1840957196138*u^4*v^4 +
      1957719728936*u^5*v^3 +
      1384898570860*u^6*v^2 +
      398780843856*u^7*v +
      44595480538*u^8) / 460332191751077888 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_1 (w : ℝ) (hl : (11 / 16) ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (20+3420*(w^2)+(-3404)*(w^2)^2+847*(w^2)^3)+(1184+3856*(w^2)+(-1709)*(w^2)^2)*((w+(5 / 8))^2)+((-2246)+624*(w^2)+118*(w^2)^2)*((w+(5 / 8))^2)^2+48*((w+(5 / 8))^2)^3 := by
  let u : ℝ := 16*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 22 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      44595480538*v^8 +
      314746844752*u*v^7 +
      796660577132*u^2*v^6 +
      1142247518504*u^3*v^5 +
      3645976081258*u^4*v^4 +
      12274959267784*u^5*v^3 +
      20478275960804*u^6*v^2 +
      16085007359992*u^7*v +
      4864100065279*u^8) / 460332191751077888 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (20+3420*(w^2)+(-3404)*(w^2)^2+847*(w^2)^3)+(1184+3856*(w^2)+(-1709)*(w^2)^2)*((w+(5 / 8))^2)+((-2246)+624*(w^2)+118*(w^2)^2)*((w+(5 / 8))^2)^2+48*((w+(5 / 8))^2)^3 := by
  rcases le_total w ((11 / 16) : ℝ) with l0 | r0
  · exact checkboundary_0 w hl l0
  · exact checkboundary_1 w r0 hr

private theorem checkT0_0 (w : ℝ) (hl : (121 / 64) ≤ w) (hr : w ≤ (153 / 64)) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 64*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 153 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      128307162153761391840931708*v^9 +
      2398555839575944174395244028*u*v^8 +
      11917141241783051652393308784*u^2*v^7 +
      28404361965657680662183398960*u^3*v^6 +
      38411438278578831089078632968*u^4*v^5 +
      31211177513641778247813785288*u^5*v^4 +
      15261705926215701501276493744*u^6*v^3 +
      4290056225853621846694512368*u^7*v^2 +
      622642555650409514834948188*u^8*v +
      37089740185818700033921564*u^9) / 19807040628566084398385987584 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_1 (w : ℝ) (hl : (153 / 64) ≤ w) (hr : w ≤ (169 / 64)) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 64*w - 153
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 169 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      37089740185818700033921564*v^9 +
      189390214683347693040467020*u*v^8 +
      340927677612263075411585648*u^2*v^7 +
      255385191780496402229428720*u^3*v^6 +
      276465107571259147866347336*u^4*v^5 +
      898732259067993550205309352*u^5*v^4 +
      1496386120578626749833787056*u^6*v^3 +
      1222470130014321533575312560*u^7*v^2 +
      495518105786814400214169980*u^8*v +
      80408968142789082750107500*u^9) / 38685626227668133590597632 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_2 (w : ℝ) (hl : (169 / 64) ≤ w) (hr : w ≤ (185 / 64)) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 64*w - 169
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 185 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      80408968142789082750107500*v^9 +
      951843320783389089287765020*u*v^8 +
      4873071849986919046164072880*u^2*v^7 +
      14154994443452925504305791024*u^3*v^6 +
      25741958116697420900794688680*u^4*v^5 +
      30448007722894554173810102024*u^5*v^4 +
      23464615375032647737065444592*u^6*v^3 +
      11378139679554318536801301488*u^7*v^2 +
      3154204459367255413439435084*u^8*v +
      381273614496011064449602748*u^9) / 38685626227668133590597632 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_3 (w : ℝ) (hl : (185 / 64) ≤ w) (hr : w ≤ (217 / 64)) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 64*w - 185
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 217 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      381273614496011064449602748*v^9 +
      3985978672657787913260404028*u*v^8 +
      17643395765296599183783612272*u^2*v^7 +
      43056320238157940993009518384*u^3*v^6 +
      63101331724384959997115488136*u^4*v^5 +
      56519536854630428881976998984*u^5*v^4 +
      29946885680779810329203953840*u^6*v^3 +
      8530400918412263764223230960*u^7*v^2 +
      1082525545576149655784259484*u^8*v +
      63181767208197159563310940*u^9) / 19807040628566084398385987584 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_4 (w : ℝ) (hl : (217 / 64) ≤ w) (hr : w ≤ (249 / 64)) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 64*w - 217
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 249 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      63181767208197159563310940*v^9 +
      54746264171399216355337436*u*v^8 +
      308166667174260248791854576*u^2*v^7 +
      10694013636371612148629169072*u^3*v^6 +
      56113584105513289014567559752*u^4*v^5 +
      136113427468727895933821028104*u^5*v^4 +
      184329348853201218234508913968*u^6*v^3 +
      144258172057645416053067801200*u^7*v^2 +
      61290765376161865020339500860*u^8*v +
      10984693462875594807594351100*u^9) / 19807040628566084398385987584 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_5 (w : ℝ) (hl : (249 / 64) ≤ w) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) (20+3420*w+(-3404)*w^2+847*w^3) := by
  let u : ℝ := 64*w - 249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (10984693462875594807594351101 +
      1174108618428702757750301845*u +
      48223646202999911097410580*u^2 +
      978109005716993329021764*u^3 +
      10821783845267132052486*u^4 +
      67566110154744187814*u^5 +
      236916049987203716*u^6 +
      452821831697876*u^7 +
      440378626149*u^8 +
      173956013*u^9) / 562949953421312 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT0 (w : ℝ) (hl : (121 / 64) ≤ w) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) (20+3420*w+(-3404)*w^2+847*w^3) := by
  rcases le_total w ((185 / 64) : ℝ) with l0 | r0
  · rcases le_total w ((153 / 64) : ℝ) with l1 | r1
    · exact checkT0_0 w hl l1
    · rcases le_total w ((169 / 64) : ℝ) with l2 | r2
      · exact checkT0_1 w r1 l2
      · exact checkT0_2 w r2 l0
  · rcases le_total w ((217 / 64) : ℝ) with l1 | r1
    · exact checkT0_3 w r0 l1
    · rcases le_total w ((249 / 64) : ℝ) with l2 | r2
      · exact checkT0_4 w r1 l2
      · exact checkT0_5 w r2

private theorem checkT1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) ((20+3420*w+(-3404)*w^2+847*w^3)+1000000) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      19180547246429311*v^9 +
      217482910388401655*u*v^8 +
      1040352176961094876*u^2*v^7 +
      2801625952782063884*u^3*v^6 +
      4725000799448353534*u^4*v^5 +
      5206003221596827182*u^5*v^4 +
      3762079699536633100*u^6*v^3 +
      1724212115645807052*u^7*v^2 +
      455722882952924983*u^8*v +
      53011911298928447*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) ((20+3420*w+(-3404)*w^2+847*w^3)+1000000) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      53011911298928447*v^9 +
      498491520427787063*u*v^8 +
      2066361215444703692*u^2*v^7 +
      4959931421656983916*u^3*v^6 +
      7603026157134379118*u^4*v^5 +
      7724039275151424190*u^5*v^4 +
      5204410148256737548*u^6*v^3 +
      2244536919728087356*u^7*v^2 +
      562754768551613623*u^8*v +
      62565069288672319*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) ((20+3420*w+(-3404)*w^2+847*w^3)+1000000) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      62565069288672319*v^9 +
      563416478644488119*u*v^8 +
      2249830600471083324*u^2*v^7 +
      5234299212143558028*u^3*v^6 +
      7829262128070403518*u^4*v^5 +
      7820113816959602030*u^5*v^4 +
      5225611748700604780*u^6*v^3 +
      2257410068754161420*u^7*v^2 +
      573356919484782007*u^8*v +
      65386895080328767*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_3 (w : ℝ) (hl : 3 ≤ w) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) ((20+3420*w+(-3404)*w^2+847*w^3)+1000000) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (65386895080328768 +
      15125136238176896*u +
      24482935767740976*u^2 +
      14764173752245392*u^3 +
      2816057566995420*u^4 +
      247548800868784*u^5 +
      17997441342392*u^6 +
      2127779447488*u^7 +
      175569595740*u^8 +
      5566592416*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT1 (w : ℝ) (hl : 0 ≤ w) :
    0 < negDisc 48 ((-2246)+624*w+118*w^2) (1184+3856*w+(-1709)*w^2) ((20+3420*w+(-3404)*w^2+847*w^3)+1000000) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkT1_0 w hl l1
    · exact checkT1_1 w r1 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · exact checkT1_2 w r0 l1
    · exact checkT1_3 w r1

theorem certifiedRow : DirProof (5 / 8) (43 / 1000000) := by
  refine ⟨48, -2246, 624, 118, 1184, 3856, -1709, 20, 3420, -3404, 847, by norm_num, ?_⟩
  intro x y hx hy
  refine cubic_bound (t := (5 / 8)) (z₀ := (11 / 8)) (A := 48)
    (B := ((-2246)+624*y+118*y^2)) (C := (1184+3856*y+(-1709)*y^2))
    (D := (20+3420*y+(-3404)*y^2+847*y^3))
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

end GL2FixedGap.Rows.D5_8
end
