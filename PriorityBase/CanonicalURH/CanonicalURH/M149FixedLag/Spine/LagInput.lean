import Mathlib

/-! Finite rational input of (571), (595), (596). The input supplies approximations
to the local data, not a precomputed determinant or predicted lag. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.FixedLag

abbrev ArrayRow := ℕ → ℕ → ℤ

namespace GermInput

/-- Rational coefficients indexed from zero. Only the requested prefix is used. -/
abbrev Series := ℕ → ℚ

def oneSeries : Series := fun j => if j = 0 then 1 else 0

def convolution (u v : Series) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (j+1), u i * v (j-i)

def power (u : Series) : ℕ → Series
  | 0 => oneSeries
  | k+1 => convolution u (power u k)

/-- The series z/(1-z). -/
def geometric : Series := fun j => if j = 0 then 0 else 1

/-- Coefficients of exp(t z/(1-z)). -/
def expSeries (t : ℚ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (j+1), (t^i / (Nat.factorial i : ℚ)) * power geometric i j

/-- The caller tests the constant coefficient before reading a reciprocal. -/
def inverse (u : Series) : ℕ → ℚ
  | 0 => (u 0)⁻¹
  | j+1 => -(∑ i ∈ Finset.range (j+1), u (i+1) * inverse u (j-i)) / u 0
termination_by j => j
decreasing_by omega

def affine (a b : ℚ) : Series := fun j => if j = 0 then a else if j = 1 then b else 0

def cutoff (m : ℕ) (x : ℚ) : ℚ :=
  if x ≤ 0 then 1 else if 1 ≤ x then 0 else
    1 - (∑ l ∈ Finset.range (m+1), (-1 : ℚ)^l * (Nat.choose m l : ℚ) *
      (max ((m : ℚ)*x - (l : ℚ)) 0)^m) / (Nat.factorial m : ℚ)

/-- All fields except the degree and the pole flag are approximations at this level.
The ordinary coefficient is that of (1-2^(1-s))^d₀ G, as in (571). -/
structure Input where
  degree : ℕ
  polar : Bool
  ordinary : ℕ → ℚ
  invThreeHalves : ℕ → ℚ
  logK : ℕ → ℚ
  logY : ℚ

def Input.order (a : Input) : ℕ := if a.polar then 2 else 0
def Input.bound (a : Input) (n : ℕ) : ℕ := n ^ (6 * (a.degree + 1))
def Input.depth (a : Input) (n : ℕ) : ℕ := 10 * (a.degree + 1) * n

def Input.term (a : Input) (k : ℕ) : Series :=
  fun j => a.invThreeHalves k * expSeries (-2 * a.logK k) j

def Input.ordinaryGerm (a : Input) (n : ℕ) : Series := fun j =>
  ∑ i ∈ Finset.range (3 * a.bound n),
    a.ordinary (i+1) * cutoff (a.depth n) (a.logK (i+1) - a.logY) * a.term (i+1) j

def Input.polarBase (a : Input) : Series := fun j => oneSeries j - 2 * a.term 2 j

/-- The two factors of (595) are computed together. -/
def Input.denom (a : Input) : Series :=
  power (convolution (affine 5 (-1)) a.polarBase) a.order

def Input.germ (a : Input) (n : ℕ) : Series :=
  convolution (convolution (power (affine 1 3) a.order) (a.ordinaryGerm n)) (inverse a.denom)

/-- Ceiling after subtracting one half rounds exact ties downward. -/
def Input.rounded (a : Input) (n j : ℕ) : ℤ :=
  if a.denom 0 = 0 then 0 else ⌈(2 : ℚ)^(20*n) * a.germ n j - 1/2⌉

def table (a : ℕ → Input) : ArrayRow := fun n => (a n).rounded n

theorem invalid_constant (a : Input) (n : ℕ) (h : a.denom 0 = 0) :
    a.rounded n 0 = 0 := by
  simp [Input.rounded, h]

end GermInput
end UniversalRHTransfer.FixedLag
end
