import Init

/-!
Numerical endpoints for the operator edition of the Emporer atlas.
The inputs copy the sixteen counts in each row of positions.js.
Each output contains eight unnormalized (real, imaginary) pairs, before
the field lookup table and gain in field.js. These are binary64
computations. In particular, Float.sin uses the platform math library.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.TorusTwo.FloatAtlas

abbrev Sample := Array Nat
abbrev Modes := Array (Float × Float)

def samples : Array Sample := #[
  #[1, 3, 12, 26, 19, 24, 24, 13, 14, 18, 20, 21, 14, 15, 13, 6],  -- 0 TorusTwo
  #[1, 48, 40, 39, 45, 29, 31, 32, 31, 42, 43, 46, 31, 32, 38, 24],  -- 1 SchwartzSampling
  #[0, 1, 5, 10, 15, 9, 16, 9, 13, 14, 18, 13, 12, 11, 10, 7],  -- 2 DomainReduction
  #[1, 9, 23, 20, 25, 25, 27, 36, 22, 22, 29, 26, 10, 28, 32, 24],  -- 3 SlotIndex
  #[10, 38, 51, 27, 56, 60, 39, 39, 57, 50, 39, 38, 58, 40, 41, 38],  -- 4 RealSlots
  #[8, 37, 35, 45, 42, 27, 40, 46, 48, 33, 66, 63, 42, 33, 40, 29],  -- 5 PeriodicSplit
  #[1, 9, 20, 17, 23, 21, 26, 22, 21, 18, 25, 33, 13, 16, 28, 22],  -- 6 PeriodicRange
  #[9, 42, 59, 29, 37, 50, 38, 21, 34, 28, 39, 43, 30, 44, 32, 46],  -- 7 BX03
  #[0, 0, 1, 13, 8, 14, 7, 10, 8, 6, 10, 12, 13, 8, 6, 3],  -- 8 Core
  #[1, 5, 15, 11, 27, 15, 10, 10, 18, 8, 21, 13, 6, 12, 24, 12]  -- 9 BX01
]

/-- One integer representative from each frequency pair, in atlas order. -/
def lattice : Array (Float × Float) := #[
  (1, 1), (0, 1), (1, 0), (1, -1), (2, 1), (1, 2), (2, -1), (1, -2)
]

/-- The selected component of t · (q, −p) equals one on the lattice. -/
def t (p q : Float) : Float :=
  if q.abs ≤ p.abs then (-1.0) / p else 1.0 / q

private def pi64 : Float := Float.ofBits 0x400921fb54442d18
private def tau : Float := 2.0 * pi64

private def centered (counts : Sample) : Array Float :=
  let slots := (Array.range 16).map (fun i => (counts.getD i 0).toFloat)
  let mean := slots.foldl (fun (s : Float) x => s + x) (0.0 : Float) / 16.0
  slots.map (fun x => x - mean)

private def pair (i j : Nat) : Nat :=
  if i < j then j * j + i else i * i + i + j

/-- Fill target cell (i,j) from a source slot, using zero beyond the square. -/
private def squareRoute (slot : Nat → Nat → Nat) (c : Array Float) : Array Float :=
  let zeros := Array.replicate 16 (0.0 : Float)
  (Array.range 16).foldl (fun (out : Array Float) k =>
    let i := k / 4
    let j := k % 4
    out.setIfInBounds (pair i j) (c.getD (slot i j) 0.0)) zeros

private def joinSlots (a : Array Float) : Modes :=
  (Array.range 8).map fun i =>
    let x := a.getD i 0.0
    let y := a.getD (i + 8) 0.0
    ((x + y) / 2.0, (x - y) / 2.0)

private def decode (counts : Sample) : Modes :=
  joinSlots (centered counts)

private def weighted (counts : Sample) (weight : Float → Float → Float) : Modes :=
  let z := decode counts
  Array.mapIdx (fun i (k : Float × Float) =>
    let w := weight k.1 k.2
    let v := z.getD i (0.0, 0.0)
    (v.1 * w, v.2 * w)) lattice

private def weightSq (p q : Float) : Float :=
  1.0 + tau * tau * (p * p + q * q)

private def sinc (x : Float) : Float :=
  if x == 0.0 then 1.0 else Float.sin (pi64 * x) / (pi64 * x)

/-- 0. Lane exchange. -/
def laneExchange (counts : Sample) : Modes :=
  let c := centered counts
  joinSlots ((Array.range 16).map fun j => c.getD (4 * (j % 4) + j / 4) 0.0)

/-- 1. Square shells. -/
def squareShells (counts : Sample) : Modes :=
  joinSlots (squareRoute (fun i j => pair j i) (centered counts))

/-- 2. Row shift. -/
def rowShift (counts : Sample) : Modes :=
  let slot := fun (i j : Nat) => pair (if j % 2 = 0 then i + 1 else i) j
  joinSlots (squareRoute slot (centered counts))

/-- 3. Radial decay. -/
def radialDecay (counts : Sample) : Modes :=
  weighted counts fun p q =>
    let w := weightSq p q
    1.0 / (w * w)

/-- 4. Spectral weight. -/
def spectralWeight (counts : Sample) : Modes :=
  weighted counts weightSq

/-- 5. Cell shift. -/
def cellShift (counts : Sample) : Modes :=
  weighted counts fun p q => weightSq p (q + 0.375)

/-- 6. Sinc packet. -/
def sincPacket (counts : Sample) : Modes :=
  weighted counts fun p q => sinc (0.375 - p) * sinc (-0.25 - q)

/-- 7. Residual matrix. -/
def residualMatrix (counts : Sample) : Modes :=
  let z := decode counts
  Array.mapIdx (fun i (v : Float × Float) =>
    let q := (lattice.getD i (0.0, 0.0)).2
    let l := z.getD ((i + 7) % 8) (0.0, 0.0)
    let r := z.getD ((i + 1) % 8) (0.0, 0.0)
    ((-q) * v.2 + (r.1 - l.1) / tau, q * v.1 + (r.2 - l.2) / tau)) z

/-- 8. Aliased trace. -/
def aliasedTrace (counts : Sample) : Modes :=
  let z := decode counts
  Array.mapIdx (fun i (v : Float × Float) =>
    let l := z.getD ((i + 7) % 8) (0.0, 0.0)
    let r := z.getD ((i + 1) % 8) (0.0, 0.0)
    (v.1 + 0.5 * (l.1 + r.1), v.2 + 0.5 * (l.2 + r.2))) z

/-- 9. Skew derivative. -/
def skewDerivative (counts : Sample) : Modes :=
  Array.mapIdx (fun i (v : Float × Float) =>
    let k := lattice.getD i (0.0, 0.0)
    let scale := t k.1 k.2
    ((-tau) * v.2 / scale, tau * v.1 / scale)) (decode counts)

def endpoints : Array (Sample → Modes) := #[
  laneExchange, squareShells, rowShift, radialDecay, spectralWeight,
  cellShift, sincPacket, residualMatrix, aliasedTrace, skewDerivative
]

/-- One row per operator and sample. The 16 unsigned decimal integers are
binary64 bit patterns in the order re₀ im₀ re₁ im₁ … re₇ im₇. -/
def report (op seed : Nat) : String :=
  match endpoints[op]?, samples[seed]? with
  | some run, some counts =>
    let words := (run counts).toList.map fun z =>
      toString z.1.toBits ++ " " ++ toString z.2.toBits
    "ATLAS " ++ toString op ++ " " ++ toString seed ++ " " ++
      String.intercalate " " words ++ " END"
  | _, _ => "Invalid operator or sample"

#eval report 0 0
#eval report 0 1
#eval report 0 2
#eval report 0 3
#eval report 0 4
#eval report 0 5
#eval report 0 6
#eval report 0 7
#eval report 0 8
#eval report 0 9

#eval report 1 0
#eval report 1 1
#eval report 1 2
#eval report 1 3
#eval report 1 4
#eval report 1 5
#eval report 1 6
#eval report 1 7
#eval report 1 8
#eval report 1 9

#eval report 2 0
#eval report 2 1
#eval report 2 2
#eval report 2 3
#eval report 2 4
#eval report 2 5
#eval report 2 6
#eval report 2 7
#eval report 2 8
#eval report 2 9

#eval report 3 0
#eval report 3 1
#eval report 3 2
#eval report 3 3
#eval report 3 4
#eval report 3 5
#eval report 3 6
#eval report 3 7
#eval report 3 8
#eval report 3 9

#eval report 4 0
#eval report 4 1
#eval report 4 2
#eval report 4 3
#eval report 4 4
#eval report 4 5
#eval report 4 6
#eval report 4 7
#eval report 4 8
#eval report 4 9

#eval report 5 0
#eval report 5 1
#eval report 5 2
#eval report 5 3
#eval report 5 4
#eval report 5 5
#eval report 5 6
#eval report 5 7
#eval report 5 8
#eval report 5 9

#eval report 6 0
#eval report 6 1
#eval report 6 2
#eval report 6 3
#eval report 6 4
#eval report 6 5
#eval report 6 6
#eval report 6 7
#eval report 6 8
#eval report 6 9

#eval report 7 0
#eval report 7 1
#eval report 7 2
#eval report 7 3
#eval report 7 4
#eval report 7 5
#eval report 7 6
#eval report 7 7
#eval report 7 8
#eval report 7 9

#eval report 8 0
#eval report 8 1
#eval report 8 2
#eval report 8 3
#eval report 8 4
#eval report 8 5
#eval report 8 6
#eval report 8 7
#eval report 8 8
#eval report 8 9

#eval report 9 0
#eval report 9 1
#eval report 9 2
#eval report 9 3
#eval report 9 4
#eval report 9 5
#eval report 9 6
#eval report 9 7
#eval report 9 8
#eval report 9 9

end EmporerAllDimensions.TorusTwo.FloatAtlas
