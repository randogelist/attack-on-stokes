import CollatzDeltaOne.PrimeTransfer.Prices.Endpoint

/-!
Thirty-four pieces of the source envelope at total 0.00057507103.
The endpoints and heights are exact. Each v is rounded up in units
of 10^(-14). The cumulative charge accounts for rounding each
interval's payment up to a multiple of 10^(-15), with the remaining
allowance assigned to the final interval.

This file verifies the numerical ledger. Realizing each pair of caps
by a source measure is a separate input.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def X0 : ℝ := 88330910208 / 14190182959
def H0 : ℝ := 8.508432619107
def s0 : ℝ := X0 / H0

theorem s0_pos : 0 < s0 := by norm_num [s0, X0, H0]

theorem X0_eq : X0 = s0 * H0 :=
  (div_mul_cancel₀ X0 (by norm_num [H0] : H0 ≠ 0)).symm

theorem yield_lower : 0.0002824420837 ≤ X0 * s0^32 := by
  norm_num [X0, s0, H0]

private structure QuoteData where
  edge : ℝ
  height : ℝ
  spent : ℝ
  cap : ℝ
  price : ℝ
  upper : ℝ

private def slope0 (p : QuoteData) : ℝ := p.price / (768 * p.cap)

private structure QuoteCheck (p q : QuoteData) : Prop where
  width_pos : 0 < q.edge - p.edge
  cap_pos : 0 < p.cap
  price_pos : 0 < p.price
  upper_pos : 0 < p.upper
  slope_bound : 1 ≤ slope0 p * p.upper^32
  payment : (q.edge - p.edge) * p.upper ≤ q.spent - p.spent
  decrease : slope0 p * (q.edge - p.edge) = p.height - q.height
  intercept : 0.00057507103 / p.cap = slope0 p * q.edge + q.height

private def rec0 : QuoteData :=
  ⟨0, 57507103 / 103431881300,
   0, 1034318813 / 1000000000, 114918831227 / 1000000000000, 131822111519439 / 100000000000000⟩

private def rec1 : QuoteData :=
  ⟨2902811594618814113280 / 794277891467676375131, 1083186345430570551 / 39713894573383818756550,
   963528653778057 / 200000000000000, 23771571 / 3125000, 77247437993 / 1000000000000, 142055779047881 / 100000000000000⟩

private def rec2 : QuoteData :=
  ⟨24810085292473781760 / 5033220479796974063, 6556485220431838 / 629152559974621757875,
   3314151375064949 / 500000000000000, 816865591 / 100000000, 3053413761 / 40000000000, 71212637610683 / 50000000000000⟩

private def rec3 : QuoteData :=
  ⟨45816175793057920 / 8223937896467867, 85914059190219 / 32895751585871468000,
   3771200193390803 / 500000000000000, 819355293 / 100000000, 76326380187 / 1000000000000, 142439343398251 / 100000000000000⟩

private def rec4 : QuoteData :=
  ⟨160534215612039680 / 28723429408327561, 4485956583721 / 1873267135325710500,
   3783940662653201 / 500000000000000, 103646169 / 12500000, 76294085289 / 1000000000000, 142494236837179 / 100000000000000⟩

private def rec5 : QuoteData :=
  ⟨91502137102650880 / 16352109361335983, 12484389511579 / 5396196089240874390,
   7577535264923253 / 1000000000000000, 435095529 / 50000000, 76163829489 / 1000000000000, 142717045272587 / 100000000000000⟩

private def rec6 : QuoteData :=
  ⟨2825119153091955200 / 504302049426085999, 3391587154987417 / 1512906148278257997000,
   3793262332267137 / 500000000000000, 1081281223 / 100000000, 3775754213 / 50000000000, 143727399491977 / 100000000000000⟩

private def rec7 : QuoteData :=
  ⟨46004305644989861376 / 8204523630372686089, 3601682684973969 / 1640904726074537217800,
   7593926745421069 / 1000000000000000, 2122916717 / 100000000, 7238357311 / 100000000000, 36746032190329 / 25000000000000⟩

private def rec8 : QuoteData :=
  ⟨23979986200717619712 / 4236820241462450957, 8308013618271741 / 4236820241462450957000,
   3835703850479841 / 500000000000000, 1197197853 / 50000000, 573289811 / 8000000000, 14758417040799 / 10000000000000⟩

private def rec9 : QuoteData :=
  ⟨4810035247714512384 / 849770094003437819, 1664683931230247 / 849770094003437819000,
   95901714770259 / 12500000000000, 39114143 / 1562500, 14274350377 / 200000000000, 4619004838567 / 3125000000000⟩

private def rec10 : QuoteData :=
  ⟨26929653497715601920 / 4460333256327249013, 2492014469107987 / 4460333256327249013000,
   1645931471699543 / 200000000000000, 686800761 / 25000000, 71198415769 / 1000000000000, 148249479254791 / 100000000000000⟩

private def rec11 : QuoteData :=
  ⟨4773863622209789440 / 790573749816925419, 790773099979331 / 1423032749670465754200,
   1028872475232973 / 125000000000000, 2844484443 / 100000000, 8891207673 / 125000000000, 37103815561479 / 25000000000000⟩

private def rec12 : QuoteData :=
  ⟨12017158506258725120 / 1990011402897583631, 3312493035663277 / 5970034208692750893000,
   4115681884745921 / 500000000000000, 1503870443 / 50000000, 35507229233 / 500000000000, 37170463195787 / 25000000000000⟩

private def rec13 : QuoteData :=
  ⟨85159510331983296 / 13733078080287007, 30684582511637 / 549323123211480280000,
   4236346097461671 / 500000000000000, 3015453657 / 100000000, 71013924887 / 1000000000000, 37173446870673 / 25000000000000⟩

private def rec14 : QuoteData :=
  ⟨6684379577525978880 / 1076065849355236333, 48824048010927 / 2152131698710472666000,
   8488777961450279 / 1000000000000000, 190357711 / 6250000, 35506537939 / 500000000000, 148740262040187 / 100000000000000⟩

private def rec15 : QuoteData :=
  ⟨1572297930657043200 / 253042283858656949, 17709944946983 / 1012169135434627796000,
   8491320423247107 / 1000000000000000, 1601182073 / 50000000, 71009688307 / 1000000000000, 14897377493883 / 10000000000000⟩

private def rec16 : QuoteData :=
  ⟨29838267590899852800 / 4801470614684162263, 72589088354089 / 4801470614684162263000,
   1698509575414549 / 200000000000000, 3405044731 / 100000000, 35502950759 / 500000000000, 18657499466543 / 12500000000000⟩

private def rec17 : QuoteData :=
  ⟨26951081428230230016 / 4336846452684122293, 325447590216677 / 21684232263420611465000,
   4246304063854619 / 500000000000000, 3710159683 / 100000000, 71000242259 / 1000000000000, 149661187630103 / 100000000000000⟩

private def rec18 : QuoteData :=
  ⟨2160197891784740864 / 347403461100721913, 30399002238139 / 5211051916510828695000,
   4249059407631747 / 500000000000000, 3856894131 / 100000000, 70999185033 / 1000000000000, 74921386098713 / 50000000000000⟩

private def rec19 : QuoteData :=
  ⟨10031833630905543680 / 1613320987188034137, 3134539663221 / 537773662396011379000,
   8498121834365033 / 1000000000000000, 3925036757 / 100000000, 7099869447 / 100000000000, 149924835428833 / 100000000000000⟩

private def rec20 : QuoteData :=
  ⟨2460198059398513440 / 395649143233836341, 18416592228647 / 3165193145870690728000,
   4249064182851289 / 500000000000000, 2007081679 / 50000000, 17749513493 / 250000000000, 37507527854443 / 25000000000000⟩

private def rec21 : QuoteData :=
  ⟨1418659203142435680 / 228144071553794119, 2014991382017 / 365030514486070590400,
   424916138424109 / 50000000000000, 1029238013 / 25000000, 8874669149 / 125000000000, 150148747820001 / 100000000000000⟩

private def rec22 : QuoteData :=
  ⟨113108501098121927040 / 18189725029202803613, 401115896400901 / 72758900116811214452000,
   4249163763637507 / 500000000000000, 5141359031 / 100000000, 22716921 / 320000000, 151195456110597 / 100000000000000⟩

private def rec23 : QuoteData :=
  ⟨13204092672242204160 / 2123430985857396043, 1454412141973 / 265428873232174505375,
   4249177835668241 / 500000000000000, 2645421713 / 50000000, 14197873297 / 200000000000, 37832749912079 / 25000000000000⟩

private def rec24 : QuoteData :=
  ⟨391957044829328944640 / 63032838667053541083, 257626703307833 / 47274629000290155812250,
   8498381573775597 / 1000000000000000, 7953266199 / 100000000, 70971446841 / 1000000000000, 76636070024487 / 50000000000000⟩

private def rec25 : QuoteData :=
  ⟨4942159254074530560 / 794770003974004321, 25696646425829 / 4768620023844025926000,
   8498461881951547 / 1000000000000000, 1644365727 / 20000000, 70969659469 / 1000000000000, 76715705459603 / 50000000000000⟩

private def rec26 : QuoteData :=
  ⟨182251745346166602240 / 29308561048818396769, 58883995567129 / 10990710393306898788375,
   8498504311990139 / 1000000000000000, 4729899489 / 50000000, 2838458717 / 40000000000, 77052972287617 / 50000000000000⟩

private def rec27 : QuoteData :=
  ⟨1033239339139752960 / 166157913755362507, 12375011001673 / 2326210792575075098000,
   8498563951324667 / 1000000000000000, 4746275807 / 50000000, 35480626367 / 500000000000, 77061302524907 / 50000000000000⟩

private def rec28 : QuoteData :=
  ⟨20927516652161350656 / 3365392118619418661, 178038022897893 / 33653921186194186610000,
   33197698230919 / 3906250000000, 4983197589 / 50000000, 70958156803 / 1000000000000, 38589401223519 / 25000000000000⟩

private def rec29 : QuoteData :=
  ⟨28077884003209608960 / 4515249239925980267, 19079534112031 / 3612199391940784213600,
   2124656137336111 / 250000000000000, 1047498967 / 10000000, 70954839033 / 1000000000000, 77299049638049 / 50000000000000⟩

private def rec30 : QuoteData :=
  ⟨62964706754493181440 / 10125444108165862183, 13355967164647 / 2531361027041465545750,
   1062329333199427 / 125000000000000, 10617555181 / 100000000, 70953910037 / 1000000000000, 77331742920589 / 50000000000000⟩

private def rec31 : QuoteData :=
  ⟨175441623847204953600 / 28212992164319549381, 74360882197519 / 14106496082159774690500,
   849864321018939 / 100000000000000, 2753698099 / 25000000, 70951323891 / 1000000000000, 38710322629601 / 25000000000000⟩

private def rec32 : QuoteData :=
  ⟨199991928197749737984 / 32128873259363756267, 1444060863433 / 22949195185259825905000,
   4254129377134253 / 500000000000000, 13278914069 / 100000000, 35475574057 / 500000000000, 31149700956259 / 20000000000000⟩

private def rec33 : QuoteData :=
  ⟨1489924196154654297600 / 239357208966456947921, 13417499764857 / 239357208966456947921000,
   2127068532271119 / 250000000000000, 4163104971 / 25000000, 14190182959 / 200000000000, 156854241847849 / 100000000000000⟩

private def rec34 : QuoteData :=
  ⟨88330910208 / 14190182959, 0,
   8508432619107 / 1000000000000, 0, 0, 0⟩

private theorem cell0 : QuoteCheck rec0 rec1 := by
  constructor <;> norm_num [slope0, rec0, rec1]

private theorem cell1 : QuoteCheck rec1 rec2 := by
  constructor <;> norm_num [slope0, rec1, rec2]

private theorem cell2 : QuoteCheck rec2 rec3 := by
  constructor <;> norm_num [slope0, rec2, rec3]

private theorem cell3 : QuoteCheck rec3 rec4 := by
  constructor <;> norm_num [slope0, rec3, rec4]

private theorem cell4 : QuoteCheck rec4 rec5 := by
  constructor <;> norm_num [slope0, rec4, rec5]

private theorem cell5 : QuoteCheck rec5 rec6 := by
  constructor <;> norm_num [slope0, rec5, rec6]

private theorem cell6 : QuoteCheck rec6 rec7 := by
  constructor <;> norm_num [slope0, rec6, rec7]

private theorem cell7 : QuoteCheck rec7 rec8 := by
  constructor <;> norm_num [slope0, rec7, rec8]

private theorem cell8 : QuoteCheck rec8 rec9 := by
  constructor <;> norm_num [slope0, rec8, rec9]

private theorem cell9 : QuoteCheck rec9 rec10 := by
  constructor <;> norm_num [slope0, rec9, rec10]

private theorem cell10 : QuoteCheck rec10 rec11 := by
  constructor <;> norm_num [slope0, rec10, rec11]

private theorem cell11 : QuoteCheck rec11 rec12 := by
  constructor <;> norm_num [slope0, rec11, rec12]

private theorem cell12 : QuoteCheck rec12 rec13 := by
  constructor <;> norm_num [slope0, rec12, rec13]

private theorem cell13 : QuoteCheck rec13 rec14 := by
  constructor <;> norm_num [slope0, rec13, rec14]

private theorem cell14 : QuoteCheck rec14 rec15 := by
  constructor <;> norm_num [slope0, rec14, rec15]

private theorem cell15 : QuoteCheck rec15 rec16 := by
  constructor <;> norm_num [slope0, rec15, rec16]

private theorem cell16 : QuoteCheck rec16 rec17 := by
  constructor <;> norm_num [slope0, rec16, rec17]

private theorem cell17 : QuoteCheck rec17 rec18 := by
  constructor <;> norm_num [slope0, rec17, rec18]

private theorem cell18 : QuoteCheck rec18 rec19 := by
  constructor <;> norm_num [slope0, rec18, rec19]

private theorem cell19 : QuoteCheck rec19 rec20 := by
  constructor <;> norm_num [slope0, rec19, rec20]

private theorem cell20 : QuoteCheck rec20 rec21 := by
  constructor <;> norm_num [slope0, rec20, rec21]

private theorem cell21 : QuoteCheck rec21 rec22 := by
  constructor <;> norm_num [slope0, rec21, rec22]

private theorem cell22 : QuoteCheck rec22 rec23 := by
  constructor <;> norm_num [slope0, rec22, rec23]

private theorem cell23 : QuoteCheck rec23 rec24 := by
  constructor <;> norm_num [slope0, rec23, rec24]

private theorem cell24 : QuoteCheck rec24 rec25 := by
  constructor <;> norm_num [slope0, rec24, rec25]

private theorem cell25 : QuoteCheck rec25 rec26 := by
  constructor <;> norm_num [slope0, rec25, rec26]

private theorem cell26 : QuoteCheck rec26 rec27 := by
  constructor <;> norm_num [slope0, rec26, rec27]

private theorem cell27 : QuoteCheck rec27 rec28 := by
  constructor <;> norm_num [slope0, rec27, rec28]

private theorem cell28 : QuoteCheck rec28 rec29 := by
  constructor <;> norm_num [slope0, rec28, rec29]

private theorem cell29 : QuoteCheck rec29 rec30 := by
  constructor <;> norm_num [slope0, rec29, rec30]

private theorem cell30 : QuoteCheck rec30 rec31 := by
  constructor <;> norm_num [slope0, rec30, rec31]

private theorem cell31 : QuoteCheck rec31 rec32 := by
  constructor <;> norm_num [slope0, rec31, rec32]

private theorem cell32 : QuoteCheck rec32 rec33 := by
  constructor <;> norm_num [slope0, rec32, rec33]

private theorem cell33 : QuoteCheck rec33 rec34 := by
  constructor <;> norm_num [slope0, rec33, rec34]

private def book0 : ℕ → QuoteData
  | 0 => rec0
  | 1 => rec1
  | 2 => rec2
  | 3 => rec3
  | 4 => rec4
  | 5 => rec5
  | 6 => rec6
  | 7 => rec7
  | 8 => rec8
  | 9 => rec9
  | 10 => rec10
  | 11 => rec11
  | 12 => rec12
  | 13 => rec13
  | 14 => rec14
  | 15 => rec15
  | 16 => rec16
  | 17 => rec17
  | 18 => rec18
  | 19 => rec19
  | 20 => rec20
  | 21 => rec21
  | 22 => rec22
  | 23 => rec23
  | 24 => rec24
  | 25 => rec25
  | 26 => rec26
  | 27 => rec27
  | 28 => rec28
  | 29 => rec29
  | 30 => rec30
  | 31 => rec31
  | 32 => rec32
  | 33 => rec33
  | _ => rec34

private theorem certified (n : ℕ) (hn : n < 34) :
    QuoteCheck (book0 n) (book0 (n+1)) := by
  interval_cases n
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
  · exact cell7
  · exact cell8
  · exact cell9
  · exact cell10
  · exact cell11
  · exact cell12
  · exact cell13
  · exact cell14
  · exact cell15
  · exact cell16
  · exact cell17
  · exact cell18
  · exact cell19
  · exact cell20
  · exact cell21
  · exact cell22
  · exact cell23
  · exact cell24
  · exact cell25
  · exact cell26
  · exact cell27
  · exact cell28
  · exact cell29
  · exact cell30
  · exact cell31
  · exact cell32
  · exact cell33

private def edge0 (n : ℕ) : ℝ := (book0 n).edge
private def height0 (n : ℕ) : ℝ := (book0 n).height
private def spent0 (n : ℕ) : ℝ := (book0 n).spent

private theorem edge_start : edge0 0 = 0 := rfl
private theorem edge_end : edge0 34 = X0 := rfl
private theorem height_end : height0 34 = 0 := rfl
private theorem spent_start : spent0 0 = 0 := rfl
private theorem spent_end : spent0 34 = H0 := by
  change (8508432619107 : ℝ) / 1000000000000 = H0
  norm_num [H0]

def C0 (i : Fin 34) : ℝ := (book0 i.val).cap
def D0 (i : Fin 34) : ℝ := (book0 i.val).price
def w0 (i : Fin 34) : ℝ := edge0 (i.val+1) - edge0 i.val
def v0 (i : Fin 34) : ℝ := (book0 i.val).upper
def b0 (i : Fin 34) : ℝ := slope0 (book0 i.val)

theorem C0_pos (i : Fin 34) : 0 < C0 i := (certified i.val i.isLt).cap_pos
theorem D0_pos (i : Fin 34) : 0 < D0 i := (certified i.val i.isLt).price_pos
theorem w0_pos (i : Fin 34) : 0 < w0 i := (certified i.val i.isLt).width_pos
theorem v0_pos (i : Fin 34) : 0 < v0 i := (certified i.val i.isLt).upper_pos
theorem b0_bound (i : Fin 34) : 1 ≤ b0 i * (v0 i)^32 := (certified i.val i.isLt).slope_bound
theorem b0_eq (i : Fin 34) : b0 i = D0 i / (768 * C0 i) := rfl

private theorem telescope0 (f : ℕ → ℝ) :
    (∑ i : Fin 34, (f (i.val+1) - f i.val)) = f 34 - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j) 34, sum_range_sub]

theorem sum_w0 : (∑ i, w0 i) = X0 := by
  unfold w0
  rw [telescope0, edge_end, edge_start, sub_zero]

theorem sum_wv0 : (∑ i, w0 i * v0 i) ≤ H0 := by
  calc
    _ ≤ ∑ i : Fin 34, (spent0 (i.val+1) - spent0 i.val) :=
      sum_le_sum fun i _ => (certified i.val i.isLt).payment
    _ = _ := by rw [telescope0, spent_end, spent_start, sub_zero]

private theorem prefix0 (i : Fin 34) :
    (∑ j ∈ univ.filter (fun j : Fin 34 => j ≤ i), w0 j) = edge0 (i.val+1) := by
  let n := i.val+1
  let f := fun j : ℕ => edge0 (min j n)
  rw [sum_filter]
  calc
    _ = ∑ j : Fin 34, (f (j.val+1) - f j.val) := by
      refine sum_congr rfl ?_
      intro j _
      dsimp only [f]
      by_cases hj : j ≤ i
      · rw [if_pos hj, w0, min_eq_left (show j.val+1 ≤ n by omega),
          min_eq_left (show j.val ≤ n by omega)]
      · rw [if_neg hj, min_eq_right (show n ≤ j.val+1 by omega),
          min_eq_right (show n ≤ j.val by omega), sub_self]
    _ = _ := by
      rw [telescope0]
      dsimp only [f]
      rw [min_eq_right (show n ≤ 34 by omega), min_eq_left (Nat.zero_le n),
        edge_start, sub_zero]

private theorem suffix0 (i : Fin 34) :
    (∑ j ∈ univ.filter (fun j : Fin 34 => i < j), b0 j * w0 j) = height0 (i.val+1) := by
  let n := i.val+1
  let f := fun j : ℕ => -height0 (max j n)
  rw [sum_filter]
  calc
    _ = ∑ j : Fin 34, (f (j.val+1) - f j.val) := by
      refine sum_congr rfl ?_
      intro j _
      dsimp only [f]
      by_cases hj : i < j
      · rw [if_pos hj, max_eq_left (show n ≤ j.val+1 by omega),
          max_eq_left (show n ≤ j.val by omega)]
        have hd : b0 j * w0 j = height0 j.val - height0 (j.val+1) :=
          (certified j.val j.isLt).decrease
        rw [hd]
        ring
      · rw [if_neg hj, max_eq_right (show j.val+1 ≤ n by omega),
          max_eq_right (show j.val ≤ n by omega), sub_self]
    _ = _ := by
      rw [telescope0]
      dsimp only [f]
      rw [max_eq_left (show n ≤ 34 by omega), max_eq_right (Nat.zero_le n),
        height_end, neg_zero, zero_sub, neg_neg]

/-- At every segment, the integral of the remaining slopes is the
height at its right endpoint. Adding back the slope times the endpoint
recovers the intercept of the corresponding source line. -/
theorem line0 (i : Fin 34) :
    0.00057507103 / C0 i =
      b0 i * (∑ j ∈ univ.filter (fun j : Fin 34 => j ≤ i), w0 j) +
      ∑ j ∈ univ.filter (fun j : Fin 34 => i < j), b0 j * w0 j := by
  rw [prefix0, suffix0]
  exact (certified i.val i.isLt).intercept

#print axioms yield_lower
#print axioms sum_w0
#print axioms sum_wv0
#print axioms b0_bound
#print axioms line0

end CollatzDeltaOne.PrimeTransfer.Prices
end
