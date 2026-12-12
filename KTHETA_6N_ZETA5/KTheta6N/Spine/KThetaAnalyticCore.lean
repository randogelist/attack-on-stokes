import Mathlib

/-! ## Outward dyadic analytic calculations -/

namespace KTheta.Analytic

/- Concrete verification of the compact ten-mass, eleven-tangent certificate.
Bounds are pairs of integers in units of 2^(-120). An invalid domain or an
unverified square-root enclosure makes the final check false. -/

def scale : Int := 1329227995784915872903807060280344576

structure Box where
  lo : Int
  hi : Int
  ok : Bool := true
deriving DecidableEq, Repr

def ceilDiv (a b : Int) : Int := -((-a) / b)

def whole (a : Int) : Box := ⟨a * scale, a * scale, true⟩

def rat (a b : Int) : Box :=
  ⟨a * scale / b, ceilDiv (a * scale) b, decide (0 < b)⟩

instance (n : Nat) : OfNat Box n where
  ofNat := whole (Int.ofNat n)

instance : Add Box where
  add x y := ⟨x.lo + y.lo, x.hi + y.hi, x.ok && y.ok⟩

instance : Neg Box where
  neg x := ⟨-x.hi, -x.lo, x.ok⟩

instance : Sub Box where
  sub x y := x + (-y)

instance : Mul Box where
  mul x y :=
    let a := x.lo * y.lo
    let b := x.lo * y.hi
    let c := x.hi * y.lo
    let d := x.hi * y.hi
    ⟨min (min a b) (min c d) / scale,
     ceilDiv (max (max a b) (max c d)) scale, x.ok && y.ok⟩

instance : Div Box where
  div x y := x * (⟨scale ^ 2 / y.hi, ceilDiv (scale ^ 2) y.lo,
                    y.ok && decide (0 < y.lo)⟩ : Box)

def withCheck (x : Box) (b : Bool) : Box := { x with ok := x.ok && b }

/-- First 64 terms and the first omitted numerator of an odd power series. -/
def oddSeries (x ratio : Box) : Box × Box :=
  (List.range 64).foldl (fun (st : Box × Box) k =>
    (st.1 + st.2 / whole (Int.ofNat (2 * k + 1)), st.2 * ratio))
    ((0 : Box), x)

def atanSeries (x : Box) : Box :=
  let (total, term) := oddSeries x (-(x * x))
  let e := term / 129
  withCheck (total + ⟨min 0 e.lo, max 0 e.hi, e.ok⟩)
    (decide (-scale ≤ 2 * x.lo ∧ 2 * x.hi ≤ scale))

def reducedLog (x : Box) : Box :=
  let u := (x - 1) / (x + 1)
  let u2 := u * u
  let (total, term) := oddSeries u u2
  let tail := 2 * term / (129 * (1 - u2))
  withCheck (2 * total + ⟨0, tail.hi, tail.ok⟩)
    (decide (scale ≤ x.lo ∧ x.hi ≤ 3 * scale))

/-- Reused leaves. The check below recomputes both enclosures. -/
def piBox : Box :=
  ⟨4175892906503776358826876457663557076,
   4175892906503776358826876457663558480, true⟩

def logTwoBox : Box :=
  ⟨921350637599661305226344307672478416,
   921350637599661305226344307672478557, true⟩

def constantsCheck : Bool :=
  decide (16 * atanSeries (rat 1 5) - 4 * atanSeries (rat 1 239) = piBox ∧
          reducedLog 2 = logTwoBox)

def atanUnit (x : Box) : Box :=
  if 2 * x.hi > scale then
    piBox / 4 + atanSeries ((x - 1) / (x + 1))
  else atanSeries x

def atanBox (x : Box) : Box :=
  withCheck
    (if x.lo > scale then piBox / 2 - atanUnit (1 / x) else atanUnit x)
    (decide (0 ≤ x.lo))

def logNormalize : Nat → Box → Int → Box × Int
  | 0, x, k => (withCheck x (decide (scale ≤ x.lo ∧ x.lo < 2 * scale)), k)
  | fuel + 1, x, k =>
    if x.lo < scale then logNormalize fuel (2 * x) (k - 1)
    else if x.lo ≥ 2 * scale then logNormalize fuel (x / 2) (k + 1)
    else (x, k)

def logBox (x : Box) : Box :=
  let (z, k) := logNormalize 32 x 0
  withCheck (whole k * logTwoBox + reducedLog z) (decide (0 < x.lo))

def fieldIntegral (c t : Box) : Box :=
  c * logBox (t * t + c * c) - 2 * c + 2 * t * atanBox (c / t)

def weights : List Int :=
  [0, 68606, 85413, 93096, 94403, 95118, 94333, 93597, 92500, 32934]

def points : List Int := [78, 94, 182, 261, 340, 419, 498, 577, 656, 735, 795]

def weightAt (masses : List Int) (j : Nat) : Box := rat (masses.getD j 0) 1000000

def weight (j : Nat) : Box := weightAt weights j

def radius (j : Nat) : Box := rat (79 * Int.ofNat (j + 1)) 1000

/- rootData is in triangular order. Cell i has an active square root for
j = 0,...,i-1. Each row of data supplies integer bounds verified by squaring. -/
def rootData : List (Int × Int) :=
  [
    (67712392758636932806469613393808188, 67712392758636932806469613393808208),
    (217940702124310194056213424434547424, 217940702124310194056213424434547431),
    (120072778133062350367600050532320737, 120072778133062350367600050532320755),
    (330654648188236456121405385374812606, 330654648188236456121405385374812613),
    (276137318692422905390094522339610653, 276137318692422905390094522339610664),
    (145318120405650889726026346175420426, 145318120405650889726026346175420441),
    (439568684231599159876982570177839023, 439568684231599159876982570177839028),
    (400174899966569170249051267207786196, 400174899966569170249051267207786204),
    (324045502833852269296667087752773341, 324045502833852269296667087752773348),
    (166785011880177299356497202105288755, 166785011880177299356497202105288772),
    (546957534922297267263176306869070474, 546957534922297267263176306869070478),
    (515831239277372910140209754182542269, 515831239277372910140209754182542275),
    (459290109580013557989764294877023855, 459290109580013557989764294877023861),
    (365730989989975535941051983883117893, 365730989989975535941051983883117901),
    (185787847443019039524349056570521812, 185787847443019039524349056570521824),
    (653573444168301968710896094028069750, 653573444168301968710896094028069754),
    (627755979125783270201586756613826819, 627755979125783270201586756613826824),
    (582188205541611223961733438187476499, 582188205541611223961733438187476504),
    (511619838310427600700992621461921277, 511619838310427600700992621461921283),
    (403128796008485372812055479248216901, 403128796008485372812055479248216907),
    (203019723985503806616122245527996134, 203019723985503806616122245527996148),
    (759741886365574041635282376681511139, 759741886365574041635282376681511144),
    (737649683999440977229592294050135499, 737649683999440977229592294050135505),
    (699280053803957464956551399619463730, 699280053803957464956551399619463735),
    (641719834451992274439090254328988343, 641719834451992274439090254328988350),
    (559072726170357286765212417031250811, 559072726170357286765212417031250817),
    (437340251181450755372452932216716313, 437340251181450755372452932216716322),
    (218899274546056417528642459307409224, 218899274546056417528642459307409240),
    (865627521476292308772247428453681373, 865627521476292308772247428453681376),
    (846303921970909462742035015119072857, 846303921970909462742035015119072861),
    (813078019434133841871035430920172491, 813078019434133841871035430920172495),
    (764138480884165689744442127246526449, 764138480884165689744442127246526454),
    (696179276613735022655036087782734470, 696179276613735022655036087782734474),
    (602801598656077322468929081160788049, 602801598656077322468929081160788055),
    (469063070850453825630258611433501993, 469063070850453825630258611433502000),
    (233702324478019294680990092027612549, 233702324478019294680990092027612564),
    (971322841818630752336056320519702994, 971322841818630752336056320519702997),
    (954142224956413449286095511666073245, 954142224956413449286095511666073249),
    (924798855313070554105930139355233107, 924798855313070554105930139355233111),
    (882079744166814165503861843182688747, 882079744166814165503861843182688751),
    (823906937880641504812559576608407595, 823906937880641504812559576608407598),
    (746677188913491850229936703667860067, 746677188913491850229936703667860072),
    (643566019563719461768085237699640160, 643566019563719461768085237699640165),
    (498772326385357201876069702355889857, 498772326385357201876069702355889865),
    (247622011412695397671132848539154617, 247622011412695397671132848539154631),
    (1051505883761606185765824317793255379, 1051505883761606185765824317793255382),
    (1035656287573937712296126710281238961, 1035656287573937712296126710281238964),
    (1008687009599618709442988756125508258, 1008687009599618709442988756125508261),
    (969670684106747660672094106855505210, 969670684106747660672094106855505214),
    (917070991163994316038045671134331413, 917070991163994316038045671134331416),
    (848365124807950882725491450502641284, 848365124807950882725491450502641288),
    (759192849073109633211257999503408932, 759192849073109633211257999503408936),
    (641069726406197544633708172255704242, 641069726406197544633708172255704249),
    (472771848868695576893755168898305531, 472771848868695576893755168898305539),
    (118331158146824101013151227908492152, 118331158146824101013151227908492181)
  ]

/-- Check that a pair is precisely the two outward-rounded integer-square-root
endpoints used in the reference checker. -/
def validateRoot (x : Box) (a b : Int) : Box :=
  let l := scale * x.lo
  let u := scale * x.hi
  ⟨a, b, x.ok && decide (0 ≤ x.lo ∧ x.lo ≤ x.hi ∧ 0 ≤ a ∧ 0 < b ∧
    a * a ≤ l ∧ l < (a + 1) * (a + 1) ∧ (b - 1) * (b - 1) ≤ u ∧ u < b * b)⟩

def checkedRoot (i j : Nat) (x : Box) : Box :=
  let (a, b) := rootData.getD (i * (i - 1) / 2 + j) (0, 0)
  validateRoot x a b

def rootFor (ps : List Int) (i j : Nat) (x : Box) : Box :=
  if ps = points then checkedRoot i j x
  else
    let a := Int.ofNat (Nat.sqrt ((scale * x.lo).toNat))
    let b := Int.ofNat (Nat.sqrt ((scale * x.hi).toNat)) + 1
    validateRoot x a b

def tangentDataAt (ms ps : List Int) (i : Nat) (t : Box) : Box × Box :=
  let alpha := rat 1 8
  let value := 5 * fieldIntegral alpha t - fieldIntegral 1 t - 2 * piBox * t
  let slope := 10 * atanBox (alpha / t) - 2 * atanBox (1 / t) - 2 * piBox
  (List.range i).foldl (fun (st : Box × Box) j =>
    let r := radius j
    let u := rootFor ps i j (t * t - r * r)
    (st.1 + 4 * weightAt ms j * logBox ((t + u) / r), st.2 + 4 * weightAt ms j / u))
    (value, slope)

def tangentData (i : Nat) (t : Box) : Box × Box := tangentDataAt weights points i t

def tangentCeilings : List Int :=
  [-1581,-1574,-1575,-1575,-1573,-1574,-1574,-1574,-1574,-1575,-1617]

structure TangentReport where
  upper : Int
  slopeHi : Int
  ok : Bool

def tangentReportAt (ms ps : List Int) (i : Nat) : TangentReport :=
  let t := rat (ps.getD i 0) 1000
  let left : Box := if i = 0 then 0 else radius (i - 1)
  let (value, slope) := tangentDataAt ms ps i t
  let atLeft := value + slope * (left - t)
  let rightOrRay :=
    if i < 10 then
      let r := radius i
      withCheck (value + slope * (r - t)) (decide (t.hi < r.lo))
    else withCheck atLeft (decide (slope.hi < 0))
  ⟨max atLeft.hi rightOrRay.hi, slope.hi, atLeft.ok && rightOrRay.ok &&
    decide (i ≤ 10 ∧ left.hi < t.lo)⟩

def tangentGateAt (ms ps : List Int) (i : Nat) : Bool :=
  let r := tangentReportAt ms ps i
  r.ok && decide (100 * r.upper < -157 * scale)

def tangentDiagnostic (i : Nat) : Bool :=
  let r := tangentReportAt weights points i
  decide (ceilDiv (1000 * r.upper) scale = tangentCeilings.getD i 0 ∧
          (i = 10 → ceilDiv (1000 * r.slopeHi) scale = -108))

def tangentCheck (i : Nat) : Bool :=
  tangentGateAt weights points i && tangentDiagnostic i

structure EnergyState where
  offset : Box
  energy : Box
  mass : Box

def energyBoundAt (ms : List Int) : Box :=
  let c := rat 9 8 + rat 15 16 * logBox 8 - rat 9 8 * logBox (rat 3 2)
  let e := (List.range 10).foldl (fun (s : EnergyState) j =>
    let w := weightAt ms j
    let r := radius j
    let l := logBox (r * r / 4)
    { offset := s.offset + 2 * w * l, energy := s.energy + w * (2 * s.mass + w) * l,
      mass := s.mass + w }) (⟨0, 0, 0⟩ : EnergyState)
  c + rat 3 4 * (e.offset - rat 157 100) - e.energy

def energyBound : Box := energyBoundAt weights

def energyGateAt (masses : List Int) : Bool :=
  let e := energyBoundAt masses
  e.ok && decide (100 * e.hi < -61 * scale)

def energyDiagnostic : Bool := decide (ceilDiv (10000 * energyBound.hi) scale = -6131)

def energyCheck : Bool := energyGateAt weights && energyDiagnostic

def shapeAt (masses ps : List Int) : Bool :=
  decide (masses.length = 10 ∧ ps.length = 11 ∧ masses.sum = 750000) &&
  masses.all (fun m => decide (0 ≤ m ∧ m ≤ 750000)) &&
  (List.range 11).all (fun i =>
    let z := ps.getD i 0
    let k := Int.ofNat i
    decide (0 ≤ z ∧ z ≤ 10000 ∧ 79 * k < z ∧ (i = 10 ∨ z < 79 * (k + 1))))

/-- The analytic gate for arbitrary raw masses and tangent points. The outer
checker independently validates the family tag and arithmetic shift. -/
def checkAt (masses ps : List Int) : Bool :=
  shapeAt masses ps && constantsCheck &&
  tangentGateAt masses ps 0 && tangentGateAt masses ps 1 && tangentGateAt masses ps 2 &&
  tangentGateAt masses ps 3 && tangentGateAt masses ps 4 && tangentGateAt masses ps 5 &&
  tangentGateAt masses ps 6 && tangentGateAt masses ps 7 && tangentGateAt masses ps 8 &&
  tangentGateAt masses ps 9 && tangentGateAt masses ps 10 && energyGateAt masses

/-- Stronger frozen diagnostic, including its exact printed rounded ceilings. -/
def check : Bool :=
  constantsCheck && tangentCheck 0 && tangentCheck 1 && tangentCheck 2 &&
  tangentCheck 3 && tangentCheck 4 && tangentCheck 5 && tangentCheck 6 &&
  tangentCheck 7 && tangentCheck 8 && tangentCheck 9 && tangentCheck 10 && energyCheck

private def fastTangentReportCheck (i : Nat) (r : TangentReport) : Bool :=
  (r.ok && decide (100 * r.upper < -157 * scale)) &&
    decide (ceilDiv (1000 * r.upper) scale = tangentCeilings.getD i 0 ∧
            (i = 10 → ceilDiv (1000 * r.slopeHi) scale = -108))

def fastTangentAt (i : Nat) : Bool :=
  fastTangentReportCheck i (tangentReportAt weights points i)

theorem tangentCheck_eq_fast (i : Nat) : tangentCheck i = fastTangentAt i := by
  rfl

private def fastEnergyReportCheck (b : Box) : Bool :=
  (b.ok && decide (100 * b.hi < -61 * scale)) &&
    decide (ceilDiv (10000 * b.hi) scale = -6131)

def fastEnergy : Bool := fastEnergyReportCheck (energyBoundAt weights)

theorem energyCheck_eq_fast : energyCheck = fastEnergy := by
  rfl

end KTheta.Analytic
