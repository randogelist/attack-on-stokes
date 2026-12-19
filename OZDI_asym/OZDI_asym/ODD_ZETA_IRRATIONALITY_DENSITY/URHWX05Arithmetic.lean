import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Trace
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# WX-05. The finite statistic and the two successive limits

The statistic has no strip family argument. It uses only prime powers up
to X and a pole polynomial. The assertion identifying its limit with the
marks of a particular object is separate from the construction.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH LanglandsAssembly
open scoped Topology

structure PrimeData where
  coeff : ℕ → ℂ
  pole : Polynomial ℂ

def diskCoord (s : ℂ) : ℂ := (s - 3) / (s + 3)

def halfPlaneCoord (w : ℂ) : ℂ := 3 * (1 + w) / (1 - w)

def degree (X : ℕ) : ℕ := max 1 ⌊Real.sqrt (Real.log (X : ℝ))⌋₊

def eta (X : ℕ) : ℝ := 1 / (4 * (degree X : ℝ))

def mesh (X : ℕ) : ℝ := 1 / (degree X : ℝ)^2

def indices (X : ℕ) : Finset ℤ :=
  Finset.Icc (-((degree X : ℤ)^3)) ((degree X : ℤ)^3)

def samplePoint (a t : ℝ) : ℂ := ⟨1/2 + a, t⟩

namespace PrimeData

variable (D : PrimeData)

def logTerm (q : ℕ) (s : ℂ) : ℂ :=
  if IsPrimePow q then D.coeff q * (q : ℂ) ^ (-s) else 0

def germ (X : ℕ) (w : ℂ) : ℂ :=
  D.pole.eval (halfPlaneCoord w) *
    Complex.exp (∑ q ∈ Finset.range (X + 1), D.logTerm q (halfPlaneCoord w))

def approx (X : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (degree X + 1),
    (iteratedDeriv k (D.germ X) 0 / (k.factorial : ℂ)) * diskCoord s ^ k

/-- Differentiate the composite in s. Division at a zero is totalized to zero. -/
def slope (X : ℕ) (s : ℂ) : ℂ := deriv (D.approx X) s / D.approx X s

def jump (X : ℕ) (t : ℝ) : ℝ :=
  (D.slope X (samplePoint (eta X) t) - D.slope X (samplePoint (-eta X) t)).re

def statistic (X : ℕ) (φ : TestFunction) : ℝ :=
  if X < 3 then 0 else
    mesh X / (2 * Real.pi) * ∑ k ∈ indices X,
      φ ((k : ℝ) * mesh X) * D.jump X ((k : ℝ) * mesh X)

theorem slope_zero {X : ℕ} {s : ℂ} (h : D.approx X s = 0) : D.slope X s = 0 := by
  rw [slope, h, div_zero]

/-- Changing any other coefficient leaves the entire function of the test
unchanged at this cutoff, including its values at exceptional denominators. -/
theorem statistic_congr {E : PrimeData} {X : ℕ} (hp : D.pole = E.pole)
    (hc : ∀ q ≤ X, IsPrimePow q → D.coeff q = E.coeff q) :
    D.statistic X = E.statistic X := by
  have hg : D.germ X = E.germ X := by
    funext w
    have hs : ∑ q ∈ Finset.range (X + 1), D.logTerm q (halfPlaneCoord w) =
        ∑ q ∈ Finset.range (X + 1), E.logTerm q (halfPlaneCoord w) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases h : IsPrimePow q
      · simp only [logTerm, if_pos h, hc q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) h]
      · simp only [logTerm, if_neg h]
    rw [germ, germ, hp, hs]
  have ha : D.approx X = E.approx X := by
    funext s
    simp only [approx, hg]
  funext φ
  simp only [statistic, jump, slope, ha]

end PrimeData

/-- The order of these limits is part of the reading. The next hypotheses
ensure that both limUnder expressions are limits. -/
def innerReading (P : ℕ → TestFunction → ℝ) (j N : ℕ) : ℝ :=
  limUnder atTop (fun X => P X (oddTest j N))

def reading (P : ℕ → TestFunction → ℝ) (j : ℕ) : ℝ :=
  limUnder atTop (innerReading P j)

variable (H : StripLFamily) (m : H.Object)

/-- Equation (5) for just the compact odd tests. -/
def CompactRecovery (P : ℕ → TestFunction → ℝ) : Prop :=
  ∀ j N, Tendsto (fun X => P X (oddTest j N)) atTop (𝓝 (∑' s, testTerm H m j N s))

theorem outer_limit {P : ℕ → TestFunction → ℝ} (hp : CompactRecovery H m P)
    {j : ℕ} (h : Summable (fullTerm H m j)) :
    Tendsto (innerReading P j) atTop (𝓝 (∑' s, lineTerm H m j s)) := by
  have he : innerReading P j = fun N => ∑' s, testTerm H m j N s :=
    funext fun N => (hp j N).limUnder_eq
  rw [he]
  exact test_limit H m h

/-- All six fields, with the full reading R and the statistic P fixed before
taking any differences. Reflection needs only the matching real part. -/
def readout {R : ℕ → ℝ} {P : ℕ → TestFunction → ℝ}
    (reflect : ReflectLeft (H.marked.nontrivialZero m))
    (disk : ∀ j, Exhausts (fullTerm H m j) (R j))
    (recover : CompactRecovery H m P) :
    AxisReadout (H.marked.nontrivialZero m) oddAnchor R (reading P) where
  divisor := divisor H m
  grows := oddAnchor_grows
  atom := (atoms_iff H m).mpr reflect
  support := supported H m
  integrable := fun j => (integral_gap H m (disk j)).1
  gap := by
    intro j
    have h := (exhausts_iff (fullTerm_nonneg H m j)).mp (disk j)
    rw [reading, (outer_limit H m recover h.summable).limUnder_eq]
    exact (integral_gap H m (disk j)).2

end Secondgen.Admission.OddURH.WX05

end
