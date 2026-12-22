import FRONTIER10C.Spine.Prefix

/-!
The ten statements in FRONTIER10C. Each E-number names a proposition.
Writing a proposition does not assert it. See main.lean for proof coverage.
All series use positive depths. In the analytic definitions the chosen point
is fixed before the prime, levels and witnesses.
-/

set_option autoImplicit false
open Filter Topology
open scoped Classical

namespace FRONTIER10C
noncomputable section

abbrev Coord := Path × ℕ
abbrev Point := {t : ℝ // 0 < t ∧ t < 1 ∧ IsAlgebraic ℚ t}
abbrev Poly := MvPolynomial Coord ℚ
abbrev Series := PowerSeries ℚ

def scale (t : ℝ) (i : Coord) (n : ℕ) : ℝ :=
  (marker i.1 n : ℝ) ^ i.2 * t ^ marker i.1 n

def tail (t : ℝ) (i : Coord) (n : ℕ) : ℝ :=
  ∑' l : ℕ, scale t i (n + l)

def value (t : ℝ) (i : Coord) : ℝ := tail t i 1

def bits (w : Path) : ℝ :=
  ∑' l : ℕ, (if w l then (1 : ℝ) else 0) / 2 ^ (l + 1)

def E01 : Prop :=
  (∀ w : Path, ∀ m n : ℕ,
    (cutoff n ≤ marker w m ∧ marker w m < cutoff (n+1)) ↔ m = n) ∧
  (∀ n : ℕ, cutoff n = 2 ^ n * Nat.factorial (2 ^ n - 1)) ∧
  (∀ a b : Path, Before a b →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (2 ^ n + 1) * marker a n ≤ marker b n)

def E02 : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ i : Coord,
    Summable (fun n : ℕ => scale t i (n + 1)) ∧
    Tendsto (fun n => tail t i n / scale t i n) atTop (𝓝 1)

def E03 : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ a b : Path, Before a b →
    ∀ q : ℝ, 0 < q →
      Tendsto (fun n => tail t (b,0) n / (tail t (a,0) n) ^ q) atTop (𝓝 0)

def E04 : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ w : Path,
    Tendsto (fun n : ℕ =>
      Real.log (Real.log (1 / tail t (w,0) n)) /
        ((n : ℝ) * 2 ^ n * Real.log 2)) atTop (𝓝 (1 + bits w)) ∧
    (∀ᶠ n in atTop,
      |Real.log (tail t (w,0) n) / Real.log t - (marker w n : ℝ)| < 1 / 2)

abbrev Expo := Path →₀ ℤ
abbrev Laurent := Expo →₀ ℝ

/-- Order by the last path where the exponents differ. -/
def Smaller (a b : Expo) : Prop :=
  ∃ w : Path, a w < b w ∧ ∀ u : Path, Before w u → a u = b u

def mon (t : ℝ) (a : Expo) (n : ℕ) : ℝ :=
  a.prod fun w z => (tail t (w,0) n) ^ z

def laur (t : ℝ) (f : Laurent) (n : ℕ) : ℝ :=
  f.sum fun a c => c * mon t a n

def Leads (f : Laurent) (a : Expo) : Prop :=
  f a ≠ 0 ∧ ∀ b : Expo, f b ≠ 0 → b ≠ a → Smaller a b

def E05 : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ a b : Expo,
    Tendsto (fun n => mon t a n / mon t b n) atTop (𝓝 0) ↔ Smaller b a

/-- The quotient formula and existence of a unique leading exponent
are a presentation of the valuation on rational expressions in tail germs. -/
def E06 : Prop :=
  (∀ f : Laurent, f ≠ 0 → ∃! a : Expo, Leads f a) ∧
  (∀ t : ℝ, 0 < t → t < 1 → ∀ f g : Laurent, ∀ a b : Expo,
    Leads f a → Leads g b →
    Tendsto (fun n => (laur t f n / laur t g n) / mon t (a - b) n)
      atTop (𝓝 (f a / g b)))

/-- Each depth contributing to coefficient m lies in [1,m].
The bounded sum makes the zero coefficient and the sentinel unambiguous. -/
def jetCoeff (i : Coord) (m : ℕ) : ℚ :=
  ∑ d ∈ Finset.range m,
    if marker i.1 (d+1) = m then (m : ℚ) ^ i.2 else 0

def jet (i : Coord) : Series := PowerSeries.mk (jetCoeff i)

def low (n : ℕ) (H : Series) : Series :=
  PowerSeries.mk fun m => if m < cutoff n then PowerSeries.coeff m H else 0

def expand (P : Poly) : Series := MvPolynomial.aeval jet P

def prefixValue (n : ℕ) (t : ℝ) (i : Coord) : ℝ :=
  ∑ d ∈ Finset.range (n-1), scale t i (d+1)

/-- The norm bound allows a separate point for each variable. -/
def E07 : Prop :=
  (∀ (P : Poly) (n : ℕ), 1 ≤ n → P.totalDegree < 2 ^ n →
    low n (expand P) = MvPolynomial.aeval (fun i => low n (jet i)) P) ∧
  (∀ (s : ℕ) (P : MvPolynomial (Fin s) ℚ) (u : Fin s → Coord) (t : Fin s → Point),
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      let y : ℝ := MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P
      y ≠ 0 → Real.exp (-C * (Nat.factorial (2 ^ n - 1) : ℝ)) ≤ |y|)

def E08 : Prop :=
  AlgebraicIndependent ℚ (fun i : Coord × Point => value i.2.val i.1)

abbrev Slot (s J : ℕ) := Fin s × Fin (J+1)

def chosen {s J : ℕ} (w : Fin s → Path) (n : ℕ) (h : Slot s J) : ℕ :=
  marker (w h.1) (n + h.2.val)

def row {s J : ℕ} (w : Fin s → Path) (n : ℕ) (u : Slot s J) :
    MvPolynomial (Slot s J) ℚ :=
  ∑ h : Fin (J+1),
    MvPolynomial.C ((marker (w u.1) (n + h.val) : ℚ) ^ u.2.val) *
      MvPolynomial.X (u.1,h)

def sampleIndex {s J : ℕ} (w : Fin s → Path) (n : ℕ) (v : Slot s J →₀ ℕ) : ℕ :=
  v.sum fun h m => m * chosen w n h

def sample {s J : ℕ} (w : Fin s → Path) (n : ℕ)
    (P : MvPolynomial (Slot s J) ℚ) (v : Slot s J →₀ ℕ) : ℚ :=
  let H : Series := MvPolynomial.aeval
    (fun u : Slot s J => jet (w u.1, u.2.val)) P
  PowerSeries.coeff (sampleIndex w n v) H

/-- The coefficient identity and injectivity on the degree-bounded class. -/
def E09 : Prop :=
  ∀ (s J D n : ℕ) (w : Fin s → Path), 1 ≤ n →
    Function.Injective (fun i => key (w i) n) → (∀ i, D < key (w i) n) →
    ∀ P : MvPolynomial (Slot s J) ℚ, P.totalDegree ≤ D →
      (∀ v : Slot s J →₀ ℕ, v.sum (fun _ m => m) ≤ D →
        sample w n P v = MvPolynomial.coeff v (MvPolynomial.aeval (row w n) P)) ∧
      (∀ Q : MvPolynomial (Slot s J) ℚ, Q.totalDegree ≤ D →
        (∀ v : Slot s J →₀ ℕ, v.sum (fun _ m => m) ≤ D →
          sample w n P v = sample w n Q v) → P = Q)

def UnitAt (q : ℚ) (p : ℕ) : Prop :=
  q.num.natAbs % p ≠ 0 ∧ q.den % p ≠ 0

def Gate (H : Series) (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ m : ℕ, 0 < m ∧ m < p ∧ UnitAt (PowerSeries.coeff m H) p

def Nonconstant (H : Series) : Prop :=
  ∃ m : ℕ, 0 < m ∧ PowerSeries.coeff m H ≠ 0

def atPoint (P : Poly) (t : Point) : ℝ := MvPolynomial.aeval (value t.val) P

def E10 : Prop :=
  ∀ (P : Poly) (t : Point),
    ((∃ p : ℕ, Gate (expand P) p) ↔ Nonconstant (expand P)) ∧
    (Nonconstant (expand P) ↔ Transcendental ℚ (atPoint P t))

end
end FRONTIER10C
