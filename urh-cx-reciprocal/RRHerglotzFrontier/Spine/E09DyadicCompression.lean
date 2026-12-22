import RRHerglotzFrontier.Spine.Row

set_option autoImplicit false
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open MeasureTheory Filter
open scoped BigOperators

def prefixSize (L : Input) (m : ℕ) : ℕ :=
  sInf {h : ℕ | L.d*m^2 ≤ h^4}

def workBound (L : Input) (m : ℕ) : ℕ :=
  L.code.bias*(m+5) + L.code.pole + L.d

def degreeCount (L : Input) (m : ℕ) : ℕ :=
  sInf {l : ℕ | 1 ≤ l ∧ 300 * workBound L m * m^3 * 3^l ≤ 4^l}

def approxValue (L : Input) (m i : ℕ) : ℚ :=
  let H := prefixSize L m
  (L.code.bias : ℚ) * harmonic (6+i) + (L.code.pole : ℚ) / (5+(i : ℚ)) -
    ∑ n ∈ Finset.Icc 2 H, (L.code.digit H n : ℚ) /
      ((H : ℚ)^4 * (n : ℚ)^(6+i))

def block (i : ℕ) : ℕ := 2 ^ Nat.log 2 (3+i)
def «first» (i : ℕ) : ℕ := block i - 3
def spanLen (m i : ℕ) : ℕ := min m (2*block i - 3) - «first» i
def middle (m l i : ℕ) : ℕ := «first» i + (spanLen m i - l)/2

def chosen (L : Input) (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m =>
    let l := degreeCount L m
    let j := middle m l i.val
    spanLen m i.val < 2*l ∨ (j ≤ i.val ∧ i.val < j+l)

abbrev Node (L : Input) (m : ℕ) := ↥(chosen L m)

/-- Signed upper arguments are essential away from the interpolation nodes. -/
def binomQ (x : ℤ) (r : ℕ) : ℚ :=
  (∏ k ∈ Finset.range r, ((x : ℚ) - (k : ℚ))) / (r.factorial : ℚ)

def W (L : Input) (m : ℕ) (i : Fin m) (j : Node L m) : ℚ :=
  let l := degreeCount L m
  let a := middle m l i.val
  let r := j.val.val - a
  if block i.val ≠ block j.val.val then 0
  else if spanLen m i.val < 2*l then (if i = j.val then 1 else 0)
  else binomQ ((i.val : ℤ) - a) r *
    binomQ ((a : ℤ) + l - 1 - i.val) (l-1-r)

def smallB (L : Input) (m : ℕ) (i j : Node L m) : ℚ :=
  (approxValue L m i.val.val + approxValue L m j.val.val) /
    (11 + (i.val.val : ℚ) + (j.val.val : ℚ))

def reconstructed (L : Input) (m : ℕ) (i j : Fin m) : ℚ :=
  ∑ r : Node L m, ∑ s : Node L m, W L m i r * smallB L m r s * W L m j s

def approxQuad (L : Input) (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * (reconstructed L m i j : ℝ) * x j

/-- C13–C16. Include cardinal interpolation and the strict energy error. -/
def E09 : Prop :=
  ∀ (L : Input) (m : ℕ), eligible L m →
    L.d*m^2 ≤ (prefixSize L m)^4 ∧
    1 ≤ degreeCount L m ∧
    300 * workBound L m * m^3 * 3^(degreeCount L m) ≤ 4^(degreeCount L m) ∧
    (chosen L m).card ≤ 2 * degreeCount L m * (1 + Nat.log 2 (m+2)) ∧
    (∀ i j : Node L m, W L m i.val j = if i = j then 1 else 0) ∧
    ∀ x : Fin m → ℝ, x ≠ 0 →
      |quad (exactGrid L) m x - approxQuad L m x| <
        21 / (100*(m : ℝ)^2) * normSq x

end URHConditional.RRHerglotzFrontier
end
