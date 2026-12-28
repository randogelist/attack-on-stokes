import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Cubic

/-! Generated from the fixed-gap integer data. Each interval has an explicit positive expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace GL2FixedGap.Rows.D1_10

private theorem checkD_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      81786*v^3 +
      354878*u*v^2 +
      330093*u^2*v +
      88039*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ 2) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 1*w - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 2 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      88039*v^3 +
      198141*u*v^2 +
      90974*u^2*v +
      11910*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_2 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ (9 / 4)) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 4*w - 8
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      381151*v^3 +
      701501*u*v^2 +
      363395*u^2*v +
      58564*u^3) / 32 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_3 (w : ℝ) (hl : (9 / 4) ≤ w) (hr : w ≤ (19 / 8)) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 8*w - 18
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 19 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      468519*v^3 +
      654745*u*v^2 +
      204739*u^2*v +
      34032*u^3) / 256 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_4 (w : ℝ) (hl : (19 / 8) ≤ w) (hr : w ≤ (39 / 16)) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 16*w - 38
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 39 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      272263*v^3 +
      406217*u*v^2 +
      690371*u^2*v +
      571936*u^3) / 2048 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_5 (w : ℝ) (hl : (39 / 16) ≤ w) (hr : w ≤ (5 / 2)) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 16*w - 39
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 40 - 16*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      571936*v^3 +
      2741245*u*v^2 +
      4507965*u^2*v +
      2354175*u^3) / 2048 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_6 (w : ℝ) (hl : (5 / 2) ≤ w) (hr : w ≤ 3) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 2*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      4597*v^3 +
      53706*u*v^2 +
      192101*u^2*v +
      158511*u^3) / 4 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkD_7 (w : ℝ) (hl : 3 ≤ w) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (39628 +
      141716*u +
      145037*u^2 +
      31038*u^3) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      ring

private theorem checkD (w : ℝ) (hl : 0 ≤ w) :
    0 < (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  rcases le_total w ((19 / 8) : ℝ) with l0 | r0
  · rcases le_total w (2 : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkD_0 w hl l2
      · exact checkD_1 w r2 l1
    · rcases le_total w ((9 / 4) : ℝ) with l2 | r2
      · exact checkD_2 w r1 l2
      · exact checkD_3 w r2 l0
  · rcases le_total w ((5 / 2) : ℝ) with l1 | r1
    · rcases le_total w ((39 / 16) : ℝ) with l2 | r2
      · exact checkD_4 w r0 l2
      · exact checkD_5 w r2 l1
    · rcases le_total w (3 : ℝ) with l2 | r2
      · exact checkD_6 w r1 l2
      · exact checkD_7 w r2

private theorem checkE1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (13 / 8)) :
    0 < 3*(81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2) := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (4826809 +
      394894213119*v^6 +
      2138444677114*u*v^5 +
      4352452465393*u^2*v^4 +
      5170928222572*u^3*v^3 +
      10366463272249*u^4*v^2 +
      13430077287918*u^5*v +
      1308904277918*u^6) / 7908243865600 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE1 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (13 / 8)) :
    0 < 3*(81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2) := by
  exact checkE1_0 w hl hr

private theorem checkE2_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (13 / 8)) :
    0 < 3*(81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+2*((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2 := by
  let u : ℝ := 8*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      310221362036735*v^8 +
      2111660346441720*u*v^7 +
      4276433777199076*u^2*v^6 +
      508118719854536*u^3*v^5 +
      2252261497105338*u^4*v^4 +
      29954438347115592*u^5*v^3 +
      37545006429421308*u^6*v^2 +
      6434745206142808*u^7*v +
      234717755769074*u^8) / 1069194570629120000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkE2 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (13 / 8)) :
    0 < 3*(81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+2*((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2 := by
  exact checkE2_0 w hl hr

private theorem checkboundary_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (13 / 32)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 32*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 13 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      166307252683044552703*v^8 +
      1254530534180537761784*u*v^7 +
      4011787577769938911204*u^2*v^6 +
      7059976002273158365128*u^3*v^5 +
      7429023528573900718010*u^4*v^4 +
      4753571016895848525768*u^5*v^3 +
      1793897400979900694244*u^6*v^2 +
      362903687408802613944*u^7*v +
      30105722706611812338*u^8) / 1751768384518750208000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_1 (w : ℝ) (hl : (13 / 32) ≤ w) (hr : w ≤ (65 / 128)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 128*w - 52
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 65 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      1973008643300511733448703*v^8 +
      13784272418499295307497464*u*v^7 +
      41641059271885118845960164*u^2*v^6 +
      70941669446822386022948808*u^3*v^5 +
      74425090425445325239226810*u^4*v^4 +
      49142691480608284118106568*u^5*v^3 +
      19903827805384198086047524*u^6*v^2 +
      4512118524912762073106904*u^7*v +
      437765865069528666398418*u^8) / 114803892847820813631488000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_2 (w : ℝ) (hl : (65 / 128) ≤ w) (hr : w ≤ (39 / 64)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 128*w - 65
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 78 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      437765865069528666398418*v^8 +
      2492135316199696589267784*u*v^7 +
      5763945344392739699173684*u^2*v^6 +
      6804393642478921319975048*u^3*v^5 +
      4132425844713095117307610*u^4*v^4 +
      1053899847329154180305608*u^5*v^3 +
      29349108402676710716644*u^6*v^2 +
      45591776806204168901624*u^7*v +
      32534560477891114275583*u^8) / 114803892847820813631488000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_3 (w : ℝ) (hl : (39 / 64) ≤ w) (hr : w ≤ (13 / 16)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 64*w - 39
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 52 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      127088126866762165138*v^8 +
      2693929288503821893784*u*v^7 +
      25004886906948017759524*u^2*v^6 +
      100158206391350307300808*u^3*v^5 +
      210163477028410870100410*u^4*v^4 +
      251938571056031683600328*u^5*v^3 +
      174382163421678294351844*u^6*v^2 +
      65003653244943138947064*u^7*v +
      10116884738880056786943*u^8) / 448452706436800053248000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_4 (w : ℝ) (hl : (13 / 16) ≤ w) (hr : w ≤ (39 / 32)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 32*w - 26
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 39 - 32*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      39519081011250221823*v^8 +
      440616903293887050744*u*v^7 +
      2018867857800295515364*u^2*v^6 +
      4942796861370011970248*u^3*v^5 +
      7039793710720469576410*u^4*v^4 +
      5921407981508577188488*u^5*v^3 +
      2830314431019114903604*u^6*v^2 +
      689018881046183157704*u^7*v +
      65485788622578571858*u^8) / 1751768384518750208000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_5 (w : ℝ) (hl : (39 / 32) ≤ w) (hr : w ≤ (169 / 128)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 128*w - 156
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 169 - 128*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      4291676643169309285351423*v^8 +
      31627881084632427997560824*u*v^7 +
      100576074261330758389809124*u^2*v^6 +
      179869319944057564297846728*u^3*v^5 +
      197355047287279445136929210*u^4*v^4 +
      135616777317739253880210888*u^5*v^3 +
      56791235826978508028245284*u^6*v^2 +
      13200434266046472898381464*u^7*v +
      1300378733959653283086738*u^8) / 114803892847820813631488000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_6 (w : ℝ) (hl : (169 / 128) ≤ w) (hr : w ≤ (351 / 256)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 256*w - 338
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 351 - 256*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      332896955893671240470205183*v^8 +
      2305107884670106354649633784*u*v^7 +
      6865763660661453088005928164*u^2*v^6 +
      11453313185026760859560186568*u^3*v^5 +
      11658516228809703150051221210*u^4*v^4 +
      7379770423650947781693274248*u^5*v^3 +
      2821044240865932150761333044*u^6*v^2 +
      592278649586374970457919304*u^7*v +
      52249056843672292121748178*u^8) / 29389796569042128289660928000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_7 (w : ℝ) (hl : (351 / 256) ≤ w) (hr : w ≤ (715 / 512)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 512*w - 702
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 715 - 512*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      13375758551980106783167533823*v^8 +
      84697435476705285179396733944*u*v^7 +
      227197115146078424692836392164*u^2*v^6 +
      334685922807790950513510965448*u^3*v^5 +
      293628173367102016400167944410*u^4*v^4 +
      156229019608217983554620884488*u^5*v^3 +
      49945436285054360459709594804*u^6*v^2 +
      9593604193076364220768422504*u^7*v +
      1059498735715917087464963058*u^8) / 7523787921674784842153197568000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_8 (w : ℝ) (hl : (715 / 512) ≤ w) (hr : w ≤ (91 / 64)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 512*w - 715
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 728 - 512*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      1059498735715917087464963058*v^8 +
      7358375578378309178670986424*u*v^7 +
      34298835982167975165027542244*u^2*v^6 +
      111908897194750602601650212808*u^3*v^5 +
      228493564328628964582135111610*u^4*v^4 +
      282651871689162969163429576648*u^5*v^3 +
      206460595520995605557267136484*u^6*v^2 +
      82155724109267982789631803384*u^7*v +
      13762374004191643296537247743*u^8) / 7523787921674784842153197568000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary_9 (w : ℝ) (hl : (91 / 64) ≤ w) (hr : w ≤ (13 / 8)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  let u : ℝ := 64*w - 91
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 104 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (815730721 +
      820301413785913187058*v^8 +
      19886799778202441634744*u*v^7 +
      180009448753553773536484*u^2*v^6 +
      755198149914163871453128*u^3*v^5 +
      1728864145617669064826810*u^4*v^4 +
      2315816965648128944635848*u^5*v^3 +
      1820949455156704923615204*u^6*v^2 +
      781333481371328558661624*u^7*v +
      141592186012065190641663*u^8) / 448452706436800053248000000 := by positivity
    _ = _ := by
      dsimp only [u, v]
      ring

private theorem checkboundary (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ (13 / 8)) :
    0 < (81787+109520*(w^2)+(-134305)*(w^2)^2+31038*(w^2)^3)+((-433670)+887347*(w^2)+(-236206)*(w^2)^2)*((w+(1 / 10))^2)+((-74837)+(-264007)*(w^2)+88024*(w^2)^2)*((w+(1 / 10))^2)^2+33073*((w+(1 / 10))^2)^3 := by
  rcases le_total w ((39 / 32) : ℝ) with l0 | r0
  · rcases le_total w ((65 / 128) : ℝ) with l1 | r1
    · rcases le_total w ((13 / 32) : ℝ) with l2 | r2
      · exact checkboundary_0 w hl l2
      · exact checkboundary_1 w r2 l1
    · rcases le_total w ((39 / 64) : ℝ) with l2 | r2
      · exact checkboundary_2 w r1 l2
      · rcases le_total w ((13 / 16) : ℝ) with l3 | r3
        · exact checkboundary_3 w r2 l3
        · exact checkboundary_4 w r3 l0
  · rcases le_total w ((351 / 256) : ℝ) with l1 | r1
    · rcases le_total w ((169 / 128) : ℝ) with l2 | r2
      · exact checkboundary_5 w r0 l2
      · exact checkboundary_6 w r2 l1
    · rcases le_total w ((715 / 512) : ℝ) with l2 | r2
      · exact checkboundary_7 w r1 l2
      · rcases le_total w ((91 / 64) : ℝ) with l3 | r3
        · exact checkboundary_8 w r2 l3
        · exact checkboundary_9 w r3 hr

private theorem checkT0_0 (w : ℝ) (hl : (169 / 64) ≤ w) (hr : w ≤ (201 / 64)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 64*w - 169
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 201 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      3174444452632524381934360804086472*v^9 +
      27891174433553457450725159712318888*u*v^8 +
      102947798710697588471332176070580512*u^2*v^7 +
      209398288112720758110865100390972192*u^3*v^6 +
      257923541307540264045568905293189488*u^4*v^5 +
      199010796090164025945215225136775728*u^5*v^4 +
      96670795965808280213800870146743456*u^6*v^3 +
      29445713927942270049234940711867808*u^7*v^2 +
      5626812283380315427534255836544520*u^8*v +
      598147511429218448540294559948648*u^9) / 154742504910672534362390528 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_1 (w : ℝ) (hl : (201 / 64) ≤ w) (hr : w ≤ (233 / 64)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 64*w - 201
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 233 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      598147511429218448540294559948648*v^9 +
      5139842922345616646191046242531144*u*v^8 +
      25549959039664679798489263959760800*u^2*v^7 +
      87321350967222970010729590411911072*u^3*v^6 +
      197454694534538428237227021257279536*u^4*v^5 +
      286437570166094302040415665376033008*u^5*v^4 +
      261107656003259210129587533879656736*u^6*v^3 +
      143685474429314285223384906493090848*u^7*v^2 +
      43352904749669315704037761923788712*u^8*v +
      5479850709334435861570819417607176*u^9) / 154742504910672534362390528 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_2 (w : ℝ) (hl : (233 / 64) ≤ w) (hr : w ≤ (265 / 64)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 64*w - 233
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 265 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (35184372088832 +
      5479850709334435861570819417607176*v^9 +
      55284408018350529804236987593140456*u*v^8 +
      239137500578763998024978711847904800*u^2*v^7 +
      577423330716918323121162470191301664*u^3*v^6 +
      848003252355753000767552008278507248*u^4*v^5 +
      771899227545663652270701954937860016*u^5*v^4 +
      423099423203727180260138072407598496*u^6*v^3 +
      128019224144950973302008539563565728*u^7*v^2 +
      17875768904869376543108957414015304*u^8*v +
      970332682315270423648769440503976*u^9) / 154742504910672534362390528 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_3 (w : ℝ) (hl : (265 / 64) ≤ w) (hr : w ≤ (273 / 64)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 64*w - 265
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 273 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (134217728 +
      970332682315270423648769440503976*v^9 +
      6447300449829448130271416852165904*u*v^8 +
      17892992627119955803846421216033248*u^2*v^7 +
      27078568012052074272593277309347456*u^3*v^6 +
      25673146897558669096089588262355056*u^4*v^5 +
      19409085393214022905685215466982048*u^5*v^4 +
      15763237919471166431025287153779424*u^6*v^3 +
      11548585458233811217013443822941440*u^7*v^2 +
      5143933801478764594612290615993896*u^8*v +
      960104617389111817210121745195216*u^9) / 590295810358705651712 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_4 (w : ℝ) (hl : (273 / 64) ≤ w) (hr : w ≤ (281 / 64)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 64*w - 273
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 281 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (134217728 +
      960104617389111817210121745195216*v^9 +
      12137949311525248115169900797519992*u*v^8 +
      67500709538605679381474325275150208*u^2*v^7 +
      214986675615663697175788190147269536*u^3*v^6 +
      431419974445163053071810293096999968*u^4*v^5 +
      566163319828461215888454994318250576*u^5*v^4 +
      486739648889610266071157504440707072*u^6*v^3 +
      264854753300028558526361911810173600*u^7*v^2 +
      82921707321761090000258081967548304*u^8*v +
      11399446759625122629686447960353528*u^9) / 590295810358705651712 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_5 (w : ℝ) (hl : (281 / 64) ≤ w) (hr : w ≤ (297 / 64)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 64*w - 281
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 297 - 64*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (68719476736 +
      11399446759625122629686447960353528*v^9 +
      141941647866356131001017930994448648*u*v^8 +
      772597811874121646111468851952918880*u^2*v^7 +
      2415286846747705551643931218966382112*u^3*v^6 +
      4785807859701556783697652611623467920*u^4*v^5 +
      6242004107345582060542205241875262448*u^5*v^4 +
      5366012128005703285049512653386163936*u^6*v^3 +
      2935359879793026680848556149787357088*u^7*v^2 +
      928135185721936070727669081684816184*u^8*v +
      129359951730889184878451781063099720*u^9) / 302231454903657293676544 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT0_6 (w : ℝ) (hl : (297 / 64) ≤ w) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  let u : ℝ := 64*w - 297
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (129359951730889184878451781063099721 +
      14756523741004162073649809242692581*u +
      653268188787299885357295369454756*u^2 +
      14638128839346931226952079406948*u^3 +
      187260934883727752689579875086*u^4 +
      1447169545412461012113318950*u^5 +
      6869972076339723173761428*u^6 +
      19599800134485151546932*u^7 +
      30873900702073662577*u^8 +
      20672693800562013*u^9) / 4398046511104 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT0 (w : ℝ) (hl : (169 / 64) ≤ w) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) (81787+109520*w+(-134305)*w^2+31038*w^3) := by
  rcases le_total w ((265 / 64) : ℝ) with l0 | r0
  · rcases le_total w ((201 / 64) : ℝ) with l1 | r1
    · exact checkT0_0 w hl l1
    · rcases le_total w ((233 / 64) : ℝ) with l2 | r2
      · exact checkT0_1 w r1 l2
      · exact checkT0_2 w r2 l0
  · rcases le_total w ((281 / 64) : ℝ) with l1 | r1
    · rcases le_total w ((273 / 64) : ℝ) with l2 | r2
      · exact checkT0_3 w r0 l2
      · exact checkT0_4 w r2 l1
    · rcases le_total w ((297 / 64) : ℝ) with l2 | r2
      · exact checkT0_5 w r1 l2
      · exact checkT0_6 w r2

private theorem checkT1_0 (w : ℝ) (hl : 0 ≤ w) (hr : w ≤ 1) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  let u : ℝ := 1*w - 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 1 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      4120064147748494062*v^9 +
      17684722092894241046108*u*v^8 +
      94672587585323973778319*u^2*v^7 +
      240003676692107058264661*u^3*v^6 +
      340640065392751387974423*u^4*v^5 +
      272808893942311445060341*u^5*v^4 +
      115388653467861341072821*u^6*v^3 +
      20648590670401019504431*u^7*v^2 +
      360523534988550938679*u^8*v +
      4742001166340388011*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_1 (w : ℝ) (hl : 1 ≤ w) (hr : w ≤ (9 / 8)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  let u : ℝ := 8*w - 8
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 9 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      310771788437283668754431*v^9 +
      193155559301287856406519*u*v^8 +
      8723017269528497522609116*u^2*v^7 +
      84247854698929837960571308*u^3*v^6 +
      293875320333673594996980418*u^4*v^5 +
      536582014050850774636397322*u^5*v^4 +
      571938390746104195918834054*u^6*v^3 +
      360321338845797183490076168*u^7*v^2 +
      124953262554486648295744010*u^8*v +
      18456399578696524060594738*u^9) / 65536 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_2 (w : ℝ) (hl : (9 / 8) ≤ w) (hr : w ≤ (5 / 4)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  let u : ℝ := 8*w - 9
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 10 - 8*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      18456399578696524060594738*v^9 +
      207261929862050784794961274*u*v^8 +
      1018790677306310275483814280*u^2*v^7 +
      2880495463876615932538567114*u^3*v^6 +
      5169353714386737906442462114*u^4*v^5 +
      6114165292511132694542969018*u^5*v^4 +
      4771690725765763074653871852*u^6*v^3 +
      2371886233288155631283373180*u^7*v^2 +
      682018769446448452207633143*u^8*v +
      86501366987346577289629567*u^9) / 65536 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_3 (w : ℝ) (hl : (5 / 4) ≤ w) (hr : w ≤ (3 / 2)) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  let u : ℝ := 4*w - 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 6 - 4*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      675791929588645135075230*v^9 +
      7589838826292661581286960*u*v^8 +
      37320991434557717664117789*u^2*v^7 +
      105566861846648326646914965*u^3*v^6 +
      189510665644944890272162516*u^4*v^5 +
      224143267502753552565945482*u^5*v^4 +
      174833862045542590812314252*u^6*v^3 +
      86799585047718518254817484*u^7*v^2 +
      24908135277193300430971031*u^8*v +
      3149893273795635670172031*u^9) / 512 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_4 (w : ℝ) (hl : (3 / 2) ≤ w) (hr : w ≤ 2) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  let u : ℝ := 2*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 2*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      49217082403056807346437*v^9 +
      550481997470243159885972*u*v^8 +
      2690207306177837647943691*u^2*v^7 +
      7543000201673329525733063*u^3*v^6 +
      13379876807606886113175563*u^4*v^5 +
      15579399764302548674127472*u^5*v^4 +
      11914905764569637588019546*u^6*v^3 +
      5774757580808245216664442*u^7*v^2 +
      1610452146008123145626823*u^8*v +
      197020885563577961669943*u^9) / 8 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_5 (w : ℝ) (hl : 2 ≤ w) (hr : w ≤ 3) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  let u : ℝ := 1*w - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 3 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      24627610695447245208742*v^9 +
      262332452275044834229344*u*v^8 +
      1204011779680291182203943*u^2*v^7 +
      3116984692679531145896013*u^3*v^6 +
      5003570719394829292183463*u^4*v^5 +
      5155431720332901137699677*u^5*v^4 +
      3409798177570727387800909*u^6*v^3 +
      1402387576551305585236359*u^7*v^2 +
      330054291943979969667391*u^8*v +
      35010812800299476008303*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_6 (w : ℝ) (hl : 3 ≤ w) (hr : w ≤ 4) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  let u : ℝ := 1*w - 3
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  let v : ℝ := 4 - 1*w
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hr]
  calc
    0 < (1 +
      35010812800299476008303*v^9 +
      300140338461410598482063*u*v^8 +
      1163075948690750615753735*u^2*v^7 +
      2784813398223042080339941*u^3*v^6 +
      4755885834294558865690605*u^4*v^5 +
      6134167497606023920939063*u^5*v^4 +
      5835860659049565377303245*u^6*v^3 +
      3772159783223743705653823*u^7*v^2 +
      1448078194365555034105104*u^8*v +
      246715107040316165451350*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u, v]
      unfold negDisc
      ring

private theorem checkT1_7 (w : ℝ) (hl : 4 ≤ w) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  let u : ℝ := 1*w - 4
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hl]
  calc
    0 < (246715107040316165451351 +
      772357768997290454957046*u +
      1069278081750685389061591*u^2 +
      747137372667657505244004*u^3 +
      328083593616004412834152*u^4 +
      123264062314094236852660*u^5 +
      43014375860243966814632*u^6 +
      10724189442239801000384*u^7 +
      1487723308138641905920*u^8 +
      84675353807102005248*u^9) / 1 := by positivity
    _ = _ := by
      dsimp only [u]
      unfold negDisc
      ring

private theorem checkT1 (w : ℝ) (hl : 0 ≤ w) :
    0 < negDisc 33073 ((-74837)+(-264007)*w+88024*w^2) ((-433670)+887347*w+(-236206)*w^2) ((81787+109520*w+(-134305)*w^2+31038*w^3)+1000000) := by
  rcases le_total w ((3 / 2) : ℝ) with l0 | r0
  · rcases le_total w ((9 / 8) : ℝ) with l1 | r1
    · rcases le_total w (1 : ℝ) with l2 | r2
      · exact checkT1_0 w hl l2
      · exact checkT1_1 w r2 l1
    · rcases le_total w ((5 / 4) : ℝ) with l2 | r2
      · exact checkT1_2 w r1 l2
      · exact checkT1_3 w r2 l0
  · rcases le_total w (3 : ℝ) with l1 | r1
    · rcases le_total w (2 : ℝ) with l2 | r2
      · exact checkT1_4 w r0 l2
      · exact checkT1_5 w r2 l1
    · rcases le_total w (4 : ℝ) with l2 | r2
      · exact checkT1_6 w r1 l2
      · exact checkT1_7 w r2

theorem certifiedRow : DirProof (1 / 10) (101075 / 1000000) := by
  refine ⟨33073, -74837, -264007, 88024, -433670, 887347, -236206, 81787, 109520, -134305, 31038, by norm_num, ?_⟩
  intro x y hx hy
  refine cubic_bound (t := (1 / 10)) (z₀ := (13 / 8)) (A := 33073)
    (B := ((-74837)+(-264007)*y+88024*y^2)) (C := ((-433670)+887347*y+(-236206)*y^2))
    (D := (81787+109520*y+(-134305)*y^2+31038*y^3))
    (by norm_num) hx hy (by norm_num) (checkD y hy) (checkT1 y hy) ?_ ?_
  · intro h
    apply checkT0 y
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (13 / 8)) h 2
    rw [Real.sq_sqrt hy, show ((13 / 8) : ℝ)^2 = (169 / 64) by norm_num] at hh
    exact hh
  · intro h
    have hz := Real.sqrt_nonneg y
    have ei := checkE1 _ hz h
    have ej := checkE2 _ hz h
    have ek := checkboundary _ hz h
    rw [Real.sq_sqrt hy] at ei ej ek
    exact ⟨ei, ej, ek⟩

end GL2FixedGap.Rows.D1_10
end
