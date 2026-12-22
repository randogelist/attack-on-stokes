import URHCXSpine.Spine.Basic

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal

/-- b is the Dirichlet column of the actual quotient V B / F.
The poles are the exact poles of B on Re s > 1/2, with repetition.
The orders below are actual finite-part orders with positive sign at zeros. -/
structure Test where
  b : ℕ → ℂ
  poles : List ℂ
  refOrd : ℂ → ℤ
  newOrd : ℂ → ℤ
  rounded : ℕ → ℤ × ℤ

def center (n : ℕ) : ℂ :=
  17 + Complex.I / (1 + ((Nat.sqrt (Nat.sqrt n) : ℕ) : ℂ))

/-- Coefficient of z^l in exp(-x z / (1-z)). -/
def J (l : ℕ) (x : ℂ) : ℂ :=
  if l = 0 then 1 else
    ∑ v ∈ Finset.Icc 1 l,
      ((Nat.choose (l-1) (v-1) : ℕ) : ℂ) * (-x)^v / (Nat.factorial v : ℂ)

def correction (t : Test) (n : ℕ) : Polynomial ℂ :=
  (t.poles.map (fun p =>
    Polynomial.C (center n - p) +
    Polynomial.C (33 - center n + p) * Polynomial.X)).prod

/-- One coefficient of order 3q. Only local data through 2^q enter. -/
def coeff (t : Test) (q : ℕ) : ℂ :=
  let n := 3*q
  let P := correction t n
  ∑ m ∈ Finset.Icc 1 (2^q : ℕ),
    t.b m * Complex.exp (-(center n) * (Real.log (m : ℝ) : ℂ)) *
    (∑ r ∈ Finset.range (n+1),
      P.coeff r * J (n-r) (33 * (Real.log (m : ℝ) : ℂ)))

def Rounded (t : Test) : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    |((t.rounded q).1 : ℝ) - (coeff t q).re| ≤ 1 ∧
    |((t.rounded q).2 : ℝ) - (coeff t q).im| ≤ 1

def energy (t : Test) (q : ℕ) : ℕ :=
  (t.rounded q).1.natAbs ^ 2 + (t.rounded q).2.natAbs ^ 2

/-- The arithmetic specification does not require the user to guess
a rounding. The floor is a mathematical choice. An effective implementation
may substitute any pair with the displayed certified error. -/
def canonical (t : Test) : Test :=
  { t with rounded := fun q => (⌊(coeff t q).re⌋, ⌊(coeff t q).im⌋) }

theorem coeff_canonical (t : Test) (q : ℕ) : coeff (canonical t) q = coeff t q := rfl

private theorem floor_error (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rounded_canonical (t : Test) : Rounded (canonical t) := by
  intro q _
  exact ⟨floor_error (coeff t q).re, floor_error (coeff t q).im⟩

def mass (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

private theorem cast_square (x : ℤ) :
    ((x.natAbs ^ 2 : ℕ) : ℝ) = (x : ℝ) ^ 2 := by
  cases x with
  | ofNat n =>
    change ((n ^ 2 : ℕ) : ℝ) = ((n : ℤ) : ℝ) ^ 2
    simp
  | negSucc n =>
    change (((n+1)^2 : ℕ) : ℝ) = ((-((n+1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2
    simp <;> ring

theorem energy_cast (t : Test) (q : ℕ) :
    (energy t q : ℝ) =
    ((t.rounded q).1 : ℝ)^2 + ((t.rounded q).2 : ℝ)^2 := by
  unfold energy
  rw [Nat.cast_add, cast_square, cast_square]

/-- At most one unit from truncation and one from coding per coordinate. -/
private theorem two_errors {a b c : ℝ} (hab : |a - b| ≤ 1) (hbc : |b - c| ≤ 1) :
    a ^ 2 ≤ 2*c^2 + 8 ∧ c ^ 2 ≤ 2*a^2 + 8 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hab
  obtain ⟨h₃, h₄⟩ := abs_le.mp hbc
  have hp : 0 ≤ (2 - (a-c)) * (2 + (a-c)) :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · nlinarith only [hp, sq_nonneg (a - 2*c)]
  · nlinarith only [hp, sq_nonneg (c - 2*a)]

theorem mass_comparison {t : Test} (codes : Rounded t) {q : ℕ} (hq : 1 ≤ q)
    {z : ℂ} (hre : |(coeff t q).re - z.re| ≤ 1)
    (him : |(coeff t q).im - z.im| ≤ 1) :
    (energy t q : ℝ) ≤ 2 * mass z + 16 ∧ mass z ≤ 2 * (energy t q : ℝ) + 16 := by
  have a := two_errors (codes q hq).1 hre
  have b := two_errors (codes q hq).2 him
  rw [energy_cast]
  unfold mass
  constructor
  · linarith only [a.1, b.1]
  · linarith only [a.2, b.2]

end URHCXSpine.Reciprocal
end
