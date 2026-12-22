import Mathlib

/-! Definitions for the frozen cut. All rows and the selector are concrete here.
No analytic realization or project conjecture is imported. -/

set_option autoImplicit false
noncomputable section

namespace CubicMoment
open Filter Finset

/-- Input the real part of the retained logarithmic derivative coefficients. -/
structure Row where
  coeff : ℕ → ℕ → ℝ  -- order m, then prime power p^j
  pole : Bool  -- true for the absolute prefix
  cost : ℕ
  positive : 1 ≤ cost

def lag (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (m.choose (j+1) : ℝ) * (-x)^j / (j.factorial : ℝ)

def correction (m : ℕ) : ℝ :=
  2 - (-6 / 7 : ℝ)^m - (-7 / 6 : ℝ)^m

def moment (R : Row) (m : ℕ) : ℝ :=
  (13 * ∑ n ∈ Finset.Icc 2 (2^m),
    R.coeff m n / (n : ℝ)^7 * lag m (13 * Real.log (n : ℝ))) -
      (if R.pole then correction m else 0)

def allowance (R : Row) (m : ℕ) : ℝ :=
  256 * (R.cost : ℝ) * (m : ℝ)^3

def Good (R : Row) (m : ℕ) : Prop := moment R m ≤ allowance R m

def CX_MOMENT (R : ℕ → Row) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, 1 ≤ m → Good (R r) m

end CubicMoment
end

set_option autoImplicit false
noncomputable section

namespace CubicDivisor
open CubicMoment Finset Filter

/-- Zero-based summation index i encodes the positive divisor i+1. -/
def term (R : ℕ → Row) (m i : ℕ) : ℝ :=
  if i+1 ∣ m then moment (R (i+1)) (m / (i+1)) / ((R (i+1)).cost : ℝ)
  else 0

def total (R : ℕ → Row) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, term R m i

def bound (m : ℕ) : ℝ := 320 * (m : ℝ)^3

def CX_DIVISOR (R : ℕ → Row) : Prop :=
  ∀ m : ℕ, 1 ≤ m → total R m ≤ bound m

/-- n ≤ ceil(3^(4k/9)) on positive n via a natural-number comparison.
The pole correction is left unchanged. -/
def cut (R : ℕ → Row) (j : ℕ) : Row where
  coeff := fun k n => if (n-1)^9 < 3^(4*k) then (R j).coeff k n else 0
  cost := (R j).cost
  positive := (R j).positive
  pole := (R j).pole

def CX_CUT (R : ℕ → Row) : Prop := CX_DIVISOR (cut R)

end CubicDivisor
end

set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicMoment CubicDivisor Finset

/- A list [a₀,...,a_{d-1}] encodes X^d + ∑ aᵢ X^i. -/
def zig (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

def unzig (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ) + 1)

def encodeList : List ℤ → ℕ
  | [] => 0
  | a :: xs => Nat.pair (zig a) (encodeList xs) + 1

def decodeList : ℕ → ℕ → List ℤ
  | 0, _ => []
  | _+1, 0 => []
  | h+1, n+1 => unzig (Nat.unpair n).1 :: decodeList h (Nat.unpair n).2

def polynomialAt (s : ℕ) : List ℤ :=
  match s with
  | 0 => [-2, 0, 0]
  | 1 => [-1, -1, 0, 0, 0]
  | 2 => [0, -1, 0]
  | 3 => [0, 0]
  | n+4 =>
    let xs := decodeList n n
    if xs = [] then [0] else xs

def evalMonic (xs : List ℤ) (x : ℕ) : ℤ :=
  xs.foldr (fun a z => a + (x : ℤ) * z) 1

def roots (xs : List ℤ) (p : ℕ) : ℕ :=
  ((range p).filter fun x => evalMonic xs x % (p : ℤ) = 0).card

def height (xs : List ℤ) : ℕ := 1 + (xs.map Int.natAbs).sum

def polyCost (xs : List ℤ) : ℕ :=
  let d := max 1 xs.length
  4 * (d * (d * (d-1) * height xs + 3))

def primeRow (cost : ℕ) (pos : 1 ≤ cost) (pole : Bool) (f : ℕ → ℕ → ℝ) : Row where
  cost := cost
  positive := pos
  pole := pole
  coeff := fun k p => if k < p ∧ Nat.Prime p then f k p else 0

def rationalRow : Row :=
  primeRow 4 (by decide) true (fun _ p => Real.log (p : ℝ))

def filtered (xs : List ℤ) : Row :=
  primeRow (polyCost xs) (by
    change 0 < polyCost xs
    let d := max 1 xs.length
    have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    change 0 < 4 * (d * (d * (d-1) * height xs + 3))
    positivity) false fun k p =>
    (roots xs p : ℝ) * Real.log (p : ℝ) *
      (169/42 - 13 * Real.log (p : ℝ) / (k : ℝ))

/- Gaussian Hecke characters with infinity type 4r. -/
def gReal (u p : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => u
  | r+2 => 2*u*gReal u p (r+1) - p^4*gReal u p r

def gaussNumerator (r p : ℕ) : ℤ :=
  ∑ a ∈ Icc 1 (Nat.sqrt p), ∑ b ∈ Icc 1 (Nat.sqrt p),
    if a^2+b^2=p then
      gReal ((a : ℤ)^4 - 6*(a : ℤ)^2*(b : ℤ)^2 + (b : ℤ)^4) (p : ℤ) r
    else 0

def gaussian (r : ℕ) : Row :=
  primeRow (2*r+6) (by omega) false fun _ p =>
    if p % 4 = 1 then
      (gaussNumerator r p : ℝ) * Real.log (p : ℝ) / (p : ℝ)^(2*r)
    else 0

/- Hecke trace on the whole level-one cusp space of even weight w. -/
abbrev Seq := ℕ → ℤ

def conv (a b : Seq) : Seq := fun n => ∑ i ∈ range (n+1), a i * b (n-i)

def powSeries (a : Seq) : ℕ → Seq
  | 0 => fun n => if n = 0 then 1 else 0
  | s+1 => conv a (powSeries a s)

def E4 : Seq := fun n =>
  if n = 0 then 1 else 240 * ∑ d ∈ n.divisors, (d : ℤ)^3

def E6 : Seq := fun n =>
  if n = 0 then 1 else -504 * ∑ d ∈ n.divisors, (d : ℤ)^5

def delta : Seq := fun n => (powSeries E4 3 n - powSeries E6 2 n) / 1728

def dim (w : ℕ) : ℕ := w/12 - (if w % 12 = 2 then 1 else 0)

def basis (w a : ℕ) : Seq :=
  let c := if w % 4 = 2 then 1 else 0
  let b := (w - 12*a - 6*c)/4
  conv (powSeries delta a) (conv (powSeries E4 b) (powSeries E6 c))

def heckeImage (w p a : ℕ) : Seq := fun n =>
  basis w a (p*n) + if p ∣ n then (p : ℤ)^(w-1) * basis w a (n/p) else 0

def eliminate (w p a : ℕ) : ℕ → Seq
  | 0 => heckeImage w p a
  | s+1 =>
    let prev := eliminate w p a s
    fun n => prev n - prev (s+1) * basis w (s+1) n

def traceTp (w p : ℕ) : ℤ :=
  ∑ i ∈ range (dim w), eliminate w p (i+1) i (i+1)

def levelOne (w : ℕ) : Row :=
  primeRow (1+2*dim w*(w+3)) (by omega) false fun _ p =>
    (traceTp w p : ℝ) * Real.log (p : ℝ) /
      ((p : ℝ)^(w/2-1) * Real.sqrt (p : ℝ))

/-- Index zero is unused. 1 = Q, 2+3s = polynomial, 3+3s = Gaussian,
4+3s = level one. -/
def coreRows : ℕ → Row
  | 0 => rationalRow
  | 1 => rationalRow
  | n+2 =>
    if n%3 = 0 then filtered (polynomialAt (n/3))
    else if n%3 = 1 then gaussian (n/3+1)
    else levelOne (12+2*(n/3))

def CX_CUT_CORE : Prop := CX_CUT coreRows

end CutConstruction
end

set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicMoment CubicDivisor Finset

/-- Raw finite Euler data over rational primes. The local roots can be
padded with zeros. No finite-order or tempered restriction is imposed. -/
structure EulerData where
  degree : ℕ
  conductor : ℕ
  shifts : Fin degree → ℂ
  root : ℕ → Fin degree → ℂ
  pole : Bool

namespace EulerData

def coeff (a : EulerData) (n : ℕ) : ℂ :=
  ∑ p ∈ n.divisors, if p.Prime then
    ∑ v ∈ Icc 1 n, if p^v = n then
      (Real.log (p : ℝ) : ℂ) * ∑ i : Fin a.degree, (a.root p i)^v
    else 0
  else 0

def gammaR (s : ℂ) : ℂ :=
  Complex.exp (-(s/2) * (Real.log Real.pi : ℂ)) * Complex.Gamma (s/2)

def prefactor (a : EulerData) (s : ℂ) : ℂ :=
  (if a.pole then s*(s-1) else 1) *
  Complex.exp ((s/2) * (Real.log (a.conductor : ℝ) : ℂ)) *
    ∏ i : Fin a.degree, gammaR (s + a.shifts i)

def cost (a : EulerData) : ℕ :=
  1 + a.degree +
    ⌈Real.log ((a.conductor : ℝ) * ∏ i : Fin a.degree, (2 + ‖a.shifts i‖)) /
       Real.log 2⌉₊

def row (a : EulerData) : Row where
  coeff := fun _ n => (a.coeff n).re
  cost := a.cost
  positive := by unfold cost; omega
  pole := a.pole

end EulerData

/-- Ambient class of completed Euler systems. Its membership specifies
analytic structure, including the open strip, without assuming RH.
The entire function is tied to the Euler data on the region Re s ≥ 2. -/
structure Atom where
  data : EulerData
  xi : ℂ → ℂ
  degree_pos : 1 ≤ data.degree
  conductor_pos : 1 ≤ data.conductor
  local_bound : ∀ p : ℕ, Nat.Prime p → ∀ i, ‖data.root p i‖ ≤ Real.sqrt p
  shift_bound : ∀ i, -(1:ℝ)/2 ≤ (data.shifts i).re
  entire : Differentiable ℂ xi
  order_one : ∀ t : ℝ, 1 < t → ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ,
    Real.log (max 1 ‖xi z‖) ≤ A * (1 + ‖z‖)^t
  strip : ∀ z : ℂ, xi z = 0 → 0 < z.re ∧ z.re < 1
  reflection : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ z : ℂ, xi z = w * star (xi (1 - star z))
  euler : ∀ z : ℂ, 2 ≤ z.re →
    HasSum (fun n : ℕ => data.coeff n * Complex.exp (-z * (Real.log (n : ℝ) : ℂ)))
      (deriv data.prefactor z / data.prefactor z - deriv xi z / xi z)

def oneCut (r : Row) : Row := cut (fun _ => r) 0

/-- The extra registry is fixed independently of the arithmetic conjecture. -/
abbrev Registry := Set Atom

def joined (extra : ℕ → Row) (j : ℕ) : Row :=
  if j % 2 = 1 then coreRows (j/2+1) else extra (j/2-1)

/-- A direct list can be inserted when one is available. -/
def CX_CUT_LIST (a : ℕ → EulerData) : Prop :=
  CX_CUT (joined (fun n => (a n).row))

/-- Each integer describes one coordinate of the finite cut. No zero,
bound, summed moment or conjecture enters the definition of a cell. -/
def part (r : Row) (k n : ℕ) : ℝ :=
  (oneCut r).coeff k n / (n : ℝ)^7 * lag k (13 * Real.log (n : ℝ))

def digit (r : Row) (k n : ℕ) : ℤ :=
  ⌊(2:ℝ)^k * part r k n⌋

abbrev Cell := ℕ × Bool × List ℤ

def cell (r : Row) (k : ℕ) : Cell :=
  (r.cost, r.pole, (List.range (2^k+1)).map (digit r k))

def code (r : Row) (k : ℕ) : ℕ :=
  Encodable.encode (k, cell r k)

def pick (S : Registry) (u : ℕ) : Row := by
  classical
  exact if h : ∃ x ∈ S, ∃ k : ℕ, code x.data.row k = u
    then (Classical.choose h).data.row else rationalRow

def UniversalRows (S : Registry) : ℕ → Row := joined (pick S)

/-- Parameterized by the intended, independently identified registry. -/
def CX_CUT_FULL (S : Registry) : Prop := CX_CUT (UniversalRows S)

/-- Closed sufficient strengthening. The ambient class can be strictly
broader than the intended family. No reverse identification is assumed. -/
def CX_CUT_ENVELOPE : Prop := CX_CUT_FULL Set.univ

end CutConstruction
end
