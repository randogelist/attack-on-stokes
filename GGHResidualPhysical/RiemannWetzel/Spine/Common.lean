import Mathlib

/-! Literal cardinal and analytic predicates common to the proof and its refinements. -/
noncomputable section
namespace RiemannWetzel
open Filter
open scoped Topology
set_option autoImplicit false

abbrev Fn := ℂ → ℂ
abbrev Config := ℕ → ℝ
def half : ℂ := 1 / 2

/-- Definitionally the CH interface used by FRONTIER10C.BorelCH. -/
def CH : Prop := Cardinal.mk ℝ = Cardinal.aleph 1

def PC (S : Set Fn) : Prop := ∀ z : ℂ, ((fun f : Fn => f z) '' S).Countable

def Wetzel (P : Fn → Prop) : Prop :=
  ∃ S : Set Fn, (¬ S.Countable) ∧ (∀ f ∈ S, P f) ∧ PC S

def Gaussian (z : ℂ) : Prop := ∃ p q : ℚ, z = (p : ℂ) + (q : ℂ) * Complex.I

def GoodAt (f : Fn) (z : ℂ) : Prop := ∀ k : ℕ, Gaussian (iteratedDeriv k f z)

def Jets (S : Set Fn) : Prop := ∀ z : ℂ, {f | f ∈ S ∧ ¬ GoodAt f z}.Countable

def JetWetzel (P : Fn → Prop) : Prop :=
  ∃ S : Set Fn, (¬ S.Countable) ∧ (∀ f ∈ S, P f) ∧ PC S ∧ Jets S

def Rich (P : Fn → Prop) : Prop :=
  ∃ tag : Fn → ℝ, ∀ A : Set ℂ, A.Countable → ∀ t : ℝ,
    ∃ f : Fn, P f ∧ tag f = t ∧ ∀ z ∈ A, GoodAt f z

def RealEven (f : Fn) : Prop :=
  (∀ s, f (1 - s) = f s) ∧ (∀ s, f (star s) = star (f s))

def maxCircle (f : Fn) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖f z‖) '' Metric.sphere half r)

/-- The upper growth bound excludes the default real-valued limsup on unbounded input. -/
def OrderOne (f : Fn) : Prop :=
  let g := fun r : ℝ => Real.log (Real.log (maxCircle f r)) / Real.log r
  (∀ᶠ r in atTop, g r ≤ 2) ∧ Filter.limsup g atTop = 1

def OnLine (f : Fn) : Prop := ∀ z : ℂ, f z = 0 → z.re = 1 / 2

def upperBand (f : Fn) (T : ℝ) : Set ℂ :=
  {z | f z = 0 ∧ 0 < z.im ∧ z.im ≤ T}

def FiniteBands (f : Fn) : Prop := ∀ T : ℝ, (upperBand f T).Finite

/-- Every use in an admissibility predicate requires finite bands separately. -/
def count (f : Fn) (T : ℝ) : ℕ := by
  classical
  exact if h : (upperBand f T).Finite then
    ∑ z ∈ h.toFinset, analyticOrderNatAt f z
  else 0

def ResolventPositive (f : Fn) : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0 → 0 < (deriv f s / f s).re

end RiemannWetzel
end
