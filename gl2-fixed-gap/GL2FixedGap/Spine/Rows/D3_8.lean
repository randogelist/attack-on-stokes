import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cubic

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.D3_8

private theorem checkD_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      4824*v^3 +
      138230*u*v^2 +
      140726*u^2*v +
      36490*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      36490*v^3 +
      78214*u*v^2 +
      13206*u^2*v +
      652*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (33 / 16)) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 16*w - 32
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      1337343*v^3 +
      2572029*u*v^2 +
      1562093*u^2*v +
      341992*u^3) / 2048 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_3 (w : ℝ) (hl : (33 / 16) ≤ w) (hr : w ≤ (17 / 8)) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 16*w - 33
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 34 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      341992*v^3 +
      489859*u*v^2 +
      427561*u^2*v +
      294279*u^3) / 2048 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_4 (w : ℝ) (hl : (17 / 8) ≤ w) (hr : w ≤ (9 / 4)) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 8*w - 17
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 18 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      36784*v^3 +
      224171*u*v^2 +
      596777*u^2*v +
      423975*u^3) / 256 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_5 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (5 / 2)) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 4*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      52996*v^3 +
      327775*u*v^2 +
      647833*u^2*v +
      387639*u^3) / 32 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_6 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      48454*v^3 +
      274133*u*v^2 +
      500417*u^2*v +
      289323*u^3) / 4 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_7 (w : ℝ) (hl : 3 ≤ w) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (72331 +
      183776*u +
      141268*u^2 +
      29170*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      ring

private theorem checkD (w : ℝ) (hl : 0 ≤ w) :
    0 < (4825+123758*w+(-121262)*w^2+29170*w^3) := by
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
    0 < 3*(4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2) := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1771561 +
      2297647103*v^6 +
      16722001914*u*v^5 +
      158700453169*u^2*v^4 +
      602763783020*u^3*v^3 +
      974896662503*u^4*v^2 +
      654444083570*u^5*v +
      120151197434*u^6) / 232202043392 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE1 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2) := by
  exact checkE1_0 w hl hr

private theorem checkE2_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+2*(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2 := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      17464864511*v^8 +
      126279668728*u*v^7 +
      1078267250448*u^2*v^6 +
      5393186907136*u^3*v^5 +
      14287535653195*u^4*v^4 +
      20288436341168*u^5*v^3 +
      14046887662580*u^6*v^2 +
      3416082072264*u^7*v +
      48702268071*u^8) / 224771578003456 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE2 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < 3*(4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+2*(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2 := by
  exact checkE2_0 w hl hr

private theorem checkboundary_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 32)) :
    0 < (4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2+32608*((w+(3 / 8))^2)^3 := by
  let u : ℝ := 32*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 11 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      25250137899007*v^8 +
      150113968193528*u*v^7 +
      370382845001700*u^2*v^6 +
      481801866821576*u^3*v^5 +
      344708616337082*u^4*v^4 +
      126984449572552*u^5*v^3 +
      19737181184324*u^6*v^2 +
      1947647268392*u^7*v +
      792321680254*u^8) / 1339148194184953856 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_1 (w : ℝ) (hl : (11 / 32) ≤ w) (hr : w ≤ (11 / 16)) :
    0 < (4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2+32608*((w+(3 / 8))^2)^3 := by
  let u : ℝ := 32*w - 11
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 22 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      792321680254*v^8 +
      10729499615672*u*v^7 +
      81210147615284*u^2*v^6 +
      301219466848200*u^3*v^5 +
      601154038405722*u^4*v^4 +
      683596051180488*u^5*v^3 +
      441767441251556*u^6*v^2 +
      150044978667512*u^7*v +
      20689217605375*u^8) / 1339148194184953856 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_2 (w : ℝ) (hl : (11 / 16) ≤ w) (hr : w ≤ (33 / 32)) :
    0 < (4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2+32608*((w+(3 / 8))^2)^3 := by
  let u : ℝ := 32*w - 22
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 33 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      20689217605375*v^8 +
      180982503018488*u*v^7 +
      658330111708388*u^2*v^6 +
      1282604522975176*u^3*v^5 +
      1430569692810842*u^4*v^4 +
      896851288452296*u^5*v^3 +
      282944358461748*u^6*v^2 +
      33679728368504*u^7*v +
      1607832474430*u^8) / 1339148194184953856 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_3 (w : ℝ) (hl : (33 / 32) ≤ w) (hr : w ≤ (143 / 128)) :
    0 < (4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2+32608*((w+(3 / 8))^2)^3 := by
  let u : ℝ := 128*w - 132
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 143 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      105370909044310015*v^8 +
      501900420853399544*u*v^7 +
      940591504038117348*u^2*v^6 +
      1192396178379907016*u^3*v^5 +
      2075463948488796602*u^4*v^4 +
      3526623253684480456*u^5*v^3 +
      3531815993318227748*u^6*v^2 +
      1796853107017817048*u^7*v +
      364530628216398670*u^8) / 87762416054105135906816 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_4 (w : ℝ) (hl : (143 / 128) ≤ w) (hr : w ≤ (77 / 64)) :
    0 < (4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2+32608*((w+(3 / 8))^2)^3 := by
  let u : ℝ := 128*w - 143
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 154 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      364530628216398670*v^8 +
      4035636944444561672*u*v^7 +
      19203302855305440116*u^2*v^6 +
      51229229117584224648*u^3*v^5 +
      83873624648115393882*u^4*v^4 +
      86438090026876557000*u^5*v^3 +
      54856925146919377124*u^6*v^2 +
      19634539578333168632*u^7*v +
      3039112411852148479*u^8) / 87762416054105135906816 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_5 (w : ℝ) (hl : (77 / 64) ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2+32608*((w+(3 / 8))^2)^3 := by
  let u : ℝ := 64*w - 77
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 88 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (214358881 +
      11871532858797454*v^8 +
      131521948155411032*u*v^7 +
      627474086267288420*u^2*v^6 +
      1685452720600365000*u^3*v^5 +
      2791540400910610362*u^4*v^4 +
      2923189023457673160*u^5*v^3 +
      1892337746404442084*u^6*v^2 +
      693171066209566712*u^7*v +
      110111015152123903*u^8) / 342821937711348187136 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (11 / 8)) :
    0 < (4825+123758*(w^2)+(-121262)*(w^2)^2+29170*(w^2)^3)+(21722+349162*(w^2)+(-107700)*(w^2)^2)*((w+(3 / 8))^2)+((-198657)+(-31245)*(w^2)+19024*(w^2)^2)*((w+(3 / 8))^2)^2+32608*((w+(3 / 8))^2)^3 := by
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
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 64*w - 121
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 185 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      140067337963832816457615553832664*v^9 +
      1524444068257704606942721208533208*u*v^8 +
      6591212043450398212539853408030816*u^2*v^7 +
      15338079410464682717014018720291296*u^3*v^6 +
      21545607046911741513356585096451152*u^4*v^5 +
      19215917755367121829290375565803984*u^5*v^4 +
      11056436913980614454180325673415904*u^6*v^3 +
      4035858003466744049307220303581536*u^7*v^2 +
      864174706996643160534858042750872*u^8*v +
      83640455165814216647000249387544*u^9) / 9903520314283042199192993792 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_1 (w : ℝ) (hl : (185 / 64) ≤ w) (hr : w ≤ (249 / 64)) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 64*w - 185
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 249 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (18014398509481984 +
      83640455165814216647000249387544*v^9 +
      641353485988012739111146446224920*u*v^8 +
      2253288235397700677917527531373920*u^2*v^7 +
      4864393822356921843000825377057504*u^3*v^6 +
      7019635958591573361669072598560208*u^4*v^5 +
      6630240030933525056413312809065296*u^5*v^4 +
      3710520987766663740775350937830880*u^6*v^3 +
      981977163217546874301680818423392*u^7*v^2 +
      51750554523039930776959918470360*u^8*v +
      1313332367622677091044057967960*u^9) / 9903520314283042199192993792 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_2 (w : ℝ) (hl : (249 / 64) ≤ w) (hr : w ≤ (265 / 64)) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 64*w - 249
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 265 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      1313332367622677091044057967960*v^9 +
      1837350504995134580005672521960*u*v^8 +
      5872132072272439072683515673312*u^2*v^7 +
      128488772168088043310533491270560*u^3*v^6 +
      593842435063093856728653711057616*u^4*v^5 +
      1285623967624460310971056756201008*u^5*v^4 +
      1561006188799770761267377559751264*u^6*v^3 +
      1099521729731810125924909200784160*u^7*v^2 +
      422015249015777907019842387143320*u^8*v +
      68577518973919968612876582992424*u^9) / 37778931862957161709568 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_3 (w : ℝ) (hl : (265 / 64) ≤ w) (hr : w ≤ (281 / 64)) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 64*w - 265
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 281 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      68577518973919968612876582992424*v^9 +
      812380092514781528011936106720312*u*v^8 +
      4222440477723839093861658957400096*u^2*v^7 +
      12650682888152664323312067662084064*u^3*v^6 +
      24102821691853416132124700777574704*u^4*v^5 +
      30315587843276156420808745510376592*u^5*v^4 +
      25195302206011840226759269336219296*u^6*v^3 +
      13353757732759456042933474117560416*u^7*v^2 +
      4098708970220764507155168506158568*u^8*v +
      555442309765457555667231235780344*u^9) / 37778931862957161709568 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_4 (w : ℝ) (hl : (281 / 64) ≤ w) (hr : w ≤ (313 / 64)) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 64*w - 281
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 313 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      555442309765457555667231235780344*v^9 +
      6799524423225824988704906353752152*u*v^8 +
      36640308724449375864468728567461856*u^2*v^7 +
      114147069460492010439413186831222496*u^3*v^6 +
      226715021311530222039844006376802576*u^4*v^5 +
      297901553680234550434304896153935824*u^5*v^4 +
      259115776278037767289739618028303456*u^6*v^3 +
      143938892670019684743582587623315552*u^7*v^2 +
      46359078443190965644896528134792120*u^8*v +
      6598587695586520205138137135354008*u^9) / 19342813113834066795298816 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_5 (w : ℝ) (hl : (313 / 64) ≤ w) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  let u : ℝ := 64*w - 313
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (6598587695586520205138137135354009 +
      407131588033991131292084565106061*u +
      10366623208600280243538378337620*u^2 +
      142933423828756258845191251540*u^3 +
      1179980189923091930676681118*u^4 +
      6076842257348821032794726*u^5 +
      19755696155007901678116*u^6 +
      39904896559518376772*u^7 +
      46609345294877009*u^8 +
      24516134613365*u^9) / 549755813888 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT0 (w : ℝ) (hl : (121 / 64) ≤ w) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) (4825+123758*w+(-121262)*w^2+29170*w^3) := by
  rcases le_total w ((265 / 64) : ℝ) with l0 | r0
  · rcases le_total w ((185 / 64) : ℝ) with l1 | r1
    · exact checkT0_0 w hl l1
    · rcases le_total w ((249 / 64) : ℝ) with l2 | r2
      · exact checkT0_1 w r1 l2
      · exact checkT0_2 w r2 l0
  · rcases le_total w ((281 / 64) : ℝ) with l1 | r1
    · exact checkT0_3 w r0 l1
    · rcases le_total w ((313 / 64) : ℝ) with l2 | r2
      · exact checkT0_4 w r1 l2
      · exact checkT0_5 w r2

private theorem checkT1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) ((4825+123758*w+(-121262)*w^2+29170*w^3)+1000000) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      3055014221821241719*v^9 +
      29500976251410124941579*u*v^8 +
      232584373795323222552216*u^2*v^7 +
      802493610589563259013092*u^3*v^6 +
      1580122343874772095508202*u^4*v^5 +
      1940178755490483114851838*u^5*v^4 +
      1520365172601897268327744*u^6*v^3 +
      742274045212161882099220*u^7*v^2 +
      206395741325879127887399*u^8*v +
      25024102413174165355871*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) ((4825+123758*w+(-121262)*w^2+29170*w^3)+1000000) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      25024102413174165355871*v^9 +
      244038102111255848518279*u*v^8 +
      1043412931495175647146260*u^2*v^7 +
      2571345253522945876817960*u^3*v^6 +
      4030114833054582055134574*u^4*v^5 +
      4170438159255161422112130*u^5*v^4 +
      2852108898966717911088644*u^6*v^3 +
      1244153898034772385128368*u^7*v^2 +
      314424201128116159528315*u^8*v +
      35110357478329416421247*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) ((4825+123758*w+(-121262)*w^2+29170*w^3)+1000000) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      35110357478329416421247*v^9 +
      317562233481813336054131*u*v^8 +
      1269258156864349797334896*u^2*v^7 +
      2944695372608453448615212*u^3*v^6 +
      4374497377491490876380146*u^4*v^5 +
      4320680360364333675366230*u^5*v^4 +
      2841825406005201023813000*u^6*v^3 +
      1202597902657981198856556*u^7*v^2 +
      297826893920409472460535*u^8*v +
      32983125991897938262015*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_3 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) ((4825+123758*w+(-121262)*w^2+29170*w^3)+1000000) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      32983125991897938262015*v^9 +
      295869373933753416255735*u*v^8 +
      1186937742764732749218156*u^2*v^7 +
      2802593778676089356672944*u^3*v^6 +
      4304532834895141967463494*u^4*v^5 +
      4472037418548398044983114*u^5*v^4 +
      3150182721956722449128524*u^6*v^3 +
      1453549658344328669103304*u^7*v^2 +
      399152175355371986966627*u^8*v +
      49739174805996614768039*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_4 (w : ℝ) (hl : 4 ≤ w) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) ((4825+123758*w+(-121262)*w^2+29170*w^3)+1000000) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (49739174805996614768040 +
      48500397898597545945724*u +
      50942548517230905019692*u^2 +
      26494660206878240044324*u^3 +
      10098117693707592023156*u^4 +
      3635221227049312248880*u^5 +
      989091299440743079432*u^6 +
      172148322191776676224*u^7 +
      17424674937969031168*u^8 +
      803344699010744320*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT1 (w : ℝ) (hl : 0 ≤ w) :
    0 < negDisc 32608 ((-198657)+(-31245)*w+19024*w^2) (21722+349162*w+(-107700)*w^2) ((4825+123758*w+(-121262)*w^2+29170*w^3)+1000000) := by
  rcases le_total w (2 : ℝ) with l0 | r0
  · rcases le_total w (1 : ℝ) with l1 | r1
    · exact checkT1_0 w hl l1
    · exact checkT1_1 w r1 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · exact checkT1_2 w r0 l1
    · rcases le_total w (4 : ℝ) with l2 | r2
      · exact checkT1_3 w r1 l2
      · exact checkT1_4 w r2

theorem certifiedRow : DirProof (3 / 8) (33275 / 1000000) := by
  refine ⟨32608, -198657, -31245, 19024, 21722, 349162, -107700, 4825, 123758, -121262, 29170, by norm_num, ?_⟩
  intro x y hx hy
  refine cubic_bound (t := (3 / 8)) (z₀ := (11 / 8)) (A := 32608)
    (B := ((-198657)+(-31245)*y+19024*y^2)) (C := (21722+349162*y+(-107700)*y^2))
    (D := (4825+123758*y+(-121262)*y^2+29170*y^3))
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

end GL2FixedGap.Rows.D3_8
end
