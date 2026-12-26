import Mathlib
import TheEndOfRH.URHEndpoint.main

/-!
WX03. First correlation targets for the represented GL₁ and GL₂ families.

The two targets are declarations of propositions, with no new axiom. Supply one fixed
arithmetic realization for each rank. In particular Rep must be the genuine
unitary cuspidal carrier (the field A.unitaryCuspidalRep of the GRC interface
has this type). The module does not import the separate BKQRH_OZI package.

For a good odd prime ℓ, choose a generator of the cyclic group of even
Dirichlet characters mod ℓ. Index its powers by 0,...,M-1, principal index 0.
The required interpretation of zero ℓ i is the complete list, counted with
analytic multiplicity, for the completed (π ⊗ χ_i) × π̃ over K, with χ_i
pulled back by the norm. This arithmetic identification is external. Marking
a sequence of points does not establish that it is the required zero list.
-/

set_option autoImplicit false
noncomputable section
namespace GrandRHGL12

open MeasureTheory TheEndOfRH TheEndOfRH.RHAxioms
open scoped BigOperators ComplexConjugate ContDiff

universe u v

def twistCount (ℓ : ℕ) : ℕ := (ℓ - 1) / 2

structure Window where
  w : ℝ → ℝ
  smooth : ContDiff ℝ ∞ w
  nonneg : ∀ y, 0 ≤ w y
  support : tsupport w ⊆ Set.Ioo (1 / 2 : ℝ) 2
  at_one : w 1 = 1

/-- The test class contains a smooth bump supported on [3/4, 5/4]. -/
def testWindow : Window := by
  let f : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨f.toFun, f.contDiff (n := (⊤ : ℕ∞)), f.nonneg', ?_,
    f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)⟩
  rw [f.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  change -((1 : ℝ) / 4) ≤ x - 1 ∧ x - 1 ≤ (1 : ℝ) / 4 at hx
  constructor <;> linarith [hx.1, hx.2]

def Window.mellin (W : Window) (s : ℂ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), (W.w y : ℂ) * (y : ℂ) ^ (s - 1)

def zeroTerm (W : Window) (X : ℝ) (ρ : ℂ) : ℂ :=
  W.mellin ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) *
    (X : ℂ) ^ ((ρ.im : ℂ) * Complex.I)

/-- Data for a single π. The finite cutoff may depend on π. -/
structure TwistZeros where
  cutoff : ℕ
  zero : ℕ → ℕ → ℕ → ℂ
  covered : ∀ (ℓ : ℕ), ℓ.Prime → cutoff < ℓ →
    ∀ i : ℕ, 0 < i → i < twistCount ℓ → ∀ j : ℕ,
      ∃ L : selectedFamilies.grand.Datum,
        selectedFamilies.grand.nontrivialZero L (zero ℓ i j)
  converges : ∀ (W : Window) (X : ℝ), 4 < X →
    ∀ (ℓ : ℕ), ℓ.Prime → cutoff < ℓ →
    ∀ i : ℕ, 0 < i → i < twistCount ℓ →
      Summable (fun j : ℕ => zeroTerm W X (zero ℓ i j))

/-- The selected Grand hypothesis supplies the line for each listed zero. -/
theorem critical_line (D : TwistZeros)
    (hGrand : GRAND_RH selectedFamilies.grand)
    (ℓ : ℕ) (hp : ℓ.Prime) (hg : D.cutoff < ℓ)
    (i : ℕ) (hi : 0 < i) (hi' : i < twistCount ℓ) (j : ℕ) :
    (D.zero ℓ i j).re = (1 : ℝ) / 2 := by
  obtain ⟨L, hL⟩ := D.covered ℓ hp hg i hi hi' j
  exact hGrand L _ hL

def Z (D : TwistZeros) (W : Window) (X : ℝ) (ℓ i : ℕ) : ℂ :=
  if i = 0 then 0 else ∑' j : ℕ, zeroTerm W X (D.zero ℓ i j)

def R (D : TwistZeros) (W : Window) (X : ℝ) (ℓ b : ℕ) : ℂ :=
  (twistCount ℓ : ℂ)⁻¹ *
    ∑ i ∈ Finset.range (twistCount ℓ),
      Z D W X ℓ ((b + i) % twistCount ℓ) * conj (Z D W X ℓ i)

def correlation (D : TwistZeros) (W : Window) (X : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ b ∈ (Finset.range (twistCount ℓ)).erase 0, ‖R D W X ℓ b‖ ^ 2

/-- The stronger log-four version of P₀. Uniform over the good moduli. -/
def LogFourth (D : TwistZeros) : Prop :=
  ∀ W : Window, ∃ C X₀ : ℝ, 0 < C ∧ 4 < X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ ℓ : ℕ, ℓ.Prime → D.cutoff < ℓ →
      5 * X < (ℓ : ℝ) → (ℓ : ℝ) < 10 * X →
        correlation D W X ℓ ≤ C * (Real.log X) ^ 4

structure Family (n : ℕ) where
  Rep : ∀ (K : Type u) [Field K] [NumberField K], ℕ → Type v
  twists : ∀ (K : Type u) [Field K] [NumberField K],
    Rep K n → TwistZeros

def FirstCorrelation {n : ℕ} (D : Family.{u,v} n) : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (π : D.Rep K n),
    LogFourth (D.twists K π)

/-- Supply the genuine arithmetic family. These definitions are goals. -/
abbrev GL1_P0 (D : Family.{u,v} 1) : Prop :=
  GRAND_RH selectedFamilies.grand → FirstCorrelation D

abbrev GL2_P0 (D : Family.{u,v} 2) : Prop :=
  GRAND_RH selectedFamilies.grand → FirstCorrelation D

end GrandRHGL12
end
