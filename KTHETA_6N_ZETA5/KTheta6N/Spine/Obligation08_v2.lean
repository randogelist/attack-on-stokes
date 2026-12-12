import KTheta6N.Spine.KThetaH1CircleAssembly
import KTheta6N.Spine.KThetaH1ActualPotential
import KTheta6N.Spine.KThetaH1EnergyScalarBridge
import Mathlib.Tactic

/-!
Obligation 8: proposed finite-affine certificate assembly for the exact
10-arc comparison potential. This candidate is NOT a premise-free proof:
its tangent-envelope estimates and endpoint rational bounds are explicit
hypotheses. No Lean compiler or axiom audit has checked this file.
-/

open Finset
open scoped BigOperators

namespace KTheta.TenObligations.O8
noncomputable section

/-- M is the same quantity in the B-tier ten-arcsine witness. -/
def commonM : ℝ := H1EnergyScalarBridge.offset - 157 / 100

def commonU : ℝ → ℝ := H1ActualPotential.comparisonPotential

def knot (i : ℕ) : ℝ := 79 * (i : ℝ) / 1000

/-- Exact finite interval cover; generated for the ten frozen radii. -/
theorem knot_cover (t : ℝ) (ht : 0 ≤ t) :
    (∃ i : ℕ, i < 10 ∧ knot i ≤ t ∧ t ≤ knot (i+1)) ∨ knot 10 ≤ t := by
  by_cases h1 : t ≤ (79 : ℝ) / 1000
  · left
    refine ⟨0, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h2 : t ≤ (158 : ℝ) / 1000
  · left
    refine ⟨1, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h3 : t ≤ (237 : ℝ) / 1000
  · left
    refine ⟨2, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h4 : t ≤ (316 : ℝ) / 1000
  · left
    refine ⟨3, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h5 : t ≤ (395 : ℝ) / 1000
  · left
    refine ⟨4, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h6 : t ≤ (474 : ℝ) / 1000
  · left
    refine ⟨5, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h7 : t ≤ (553 : ℝ) / 1000
  · left
    refine ⟨6, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h8 : t ≤ (632 : ℝ) / 1000
  · left
    refine ⟨7, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h9 : t ≤ (711 : ℝ) / 1000
  · left
    refine ⟨8, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  by_cases h10 : t ≤ (790 : ℝ) / 1000
  · left
    refine ⟨9, by norm_num, ?_, ?_⟩ <;> norm_num [knot] at * <;> linarith
  · right
    norm_num [knot] at *
    linarith

/-- If a function lies below a line on an interval, bounds on the line
at both endpoints give a bound on the entire interval. -/
theorem affine_interval_bound (f : ℝ → ℝ) (a b l r M t : ℝ)
    (hlt : l ≤ t) (htr : t ≤ r)
    (henv : f t ≤ a + b*t)
    (hl : a+b*l ≤ M) (hr : a+b*r ≤ M) : f t ≤ M := by
  by_cases hb : 0 ≤ b
  · have hm : 0 ≤ b * (r-t) := mul_nonneg hb (sub_nonneg.mpr htr)
    nlinarith
  · have hm : b * (t-l) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hb))
        (sub_nonneg.mpr hlt)
    nlinarith

/-- Finite-envelope reduction of the precise common-witness global bound.
The envelope and endpoint hypotheses are the mathematical facts that the
B-tier tangent certificate must still be proved to establish in Lean. -/
theorem global_of_tangent_envelopes
    (a b : ℕ → ℝ)
    (henv : ∀ i : ℕ, i < 10 → ∀ t : ℝ,
      knot i ≤ t → t ≤ knot (i+1) →
      H1CircleAssembly.TotalPotential commonU t ≤ a i + b i*t)
    (hleft : ∀ i : ℕ, i < 10 → a i + b i * knot i ≤ commonM)
    (hright : ∀ i : ℕ, i < 10 → a i + b i * knot (i+1) ≤ commonM)
    (htail : ∀ t : ℝ, knot 10 ≤ t →
      H1CircleAssembly.TotalPotential commonU t ≤ a 10 + b 10*t)
    (htailval : a 10 + b 10 * knot 10 ≤ commonM)
    (htailslope : b 10 ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → H1CircleAssembly.TotalPotential commonU t ≤ commonM := by
  intro t ht
  rcases knot_cover t ht with ⟨i, hi, hli, hir⟩ | hlarge
  · exact affine_interval_bound _ _ _ _ _ _ _ hli hir
      (henv i hi t hli hir) (hleft i hi) (hright i hi)
  · have hm : b 10 * (t - knot 10) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg htailslope (sub_nonneg.mpr hlarge)
    have hp := htail t hlarge
    nlinarith

/-! The following fixed rational lines are derived by outward-rounding the
B-tier tangent certificate. For each cell let q be the rational tangent
point in the manuscript, [vLo,vHi] enclose G(q), [dLo,dHi] enclose G'(q),
and lo be the cell's left endpoint. The chosen b is dHi rounded upward to
1e-9, and the chosen a is vHi - b*q + (b-dLo)*(q-lo) rounded upward to
1e-9. Since b >= dHi, this bounds the exact tangent for every t >= lo,
including the final ray. The lines bound the shifted potential
`TotalPotential commonU t - offset` if the analytic tangent argument and
interval enclosures hold. Their validity is an explicit research input,
not asserted or introduced as an axiom here. -/

def tangentA : ℕ → ℝ
  | 0 => (-1645852215 : ℝ) / 1000000000
  | 1 => (-1575645522 : ℝ) / 1000000000
  | 2 => (-1575243171 : ℝ) / 1000000000
  | 3 => (-1574923646 : ℝ) / 1000000000
  | 4 => (-1576071059 : ℝ) / 1000000000
  | 5 => (-1575884628 : ℝ) / 1000000000
  | 6 => (-1576063068 : ℝ) / 1000000000
  | 7 => (-1575873184 : ℝ) / 1000000000
  | 8 => (-1576107213 : ℝ) / 1000000000
  | 9 => (-1577507014 : ℝ) / 1000000000
  | _ => (-1531957604 : ℝ) / 1000000000

def tangentB : ℕ → ℝ
  | 0 => (810664880 : ℝ) / 1000000000
  | 1 => (-1215887 : ℝ) / 1000000000
  | 2 => (-2840061 : ℝ) / 1000000000
  | 3 => (-3148185 : ℝ) / 1000000000
  | 4 => (1016639 : ℝ) / 1000000000
  | 5 => (427664 : ℝ) / 1000000000
  | 6 => (757285 : ℝ) / 1000000000
  | 7 => (361406 : ℝ) / 1000000000
  | 8 => (705231 : ℝ) / 1000000000
  | 9 => (2561067 : ℝ) / 1000000000
  | _ => (-108239894 : ℝ) / 1000000000

/-- The noncircular research input is the eleven fixed affine bounds, not
an unspecified envelope that may be chosen equal to the desired cap. -/
def TangentEnvelopeResearch : Prop :=
  (∀ i : ℕ, i < 10 → ∀ t : ℝ,
    knot i ≤ t → t ≤ knot (i+1) →
    H1CircleAssembly.TotalPotential commonU t - H1EnergyScalarBridge.offset ≤
      tangentA i + tangentB i*t) ∧
  (∀ t : ℝ, knot 10 ≤ t →
    H1CircleAssembly.TotalPotential commonU t - H1EnergyScalarBridge.offset ≤
      tangentA 10 + tangentB 10*t)

/-- Exact rational certificate at the two endpoints of each finite cell. -/
theorem finite_left_certificate (i : ℕ) (hi : i < 10) :
    tangentA i + tangentB i*knot i ≤ (-157/100 : ℝ) := by
  interval_cases i <;> norm_num [tangentA, tangentB, knot] at *

theorem finite_right_certificate (i : ℕ) (hi : i < 10) :
    tangentA i + tangentB i*knot (i+1) ≤ (-157/100 : ℝ) := by
  interval_cases i <;> norm_num [tangentA, tangentB, knot] at *

theorem tail_certificate :
    tangentA 10 + tangentB 10*knot 10 ≤ (-157/100 : ℝ) := by
  norm_num [tangentA, tangentB, knot]

theorem tail_slope_certificate : tangentB 10 ≤ 0 := by
  norm_num [tangentB]

/-- Exact obligation 8 for the common witness, conditional only on the
fixed eleven research envelope inequalities above. The finite rational signs
are proved inside this file, subject to external compilation and audit. -/
theorem global_of_fixed_tangent_research
    (h : TangentEnvelopeResearch) :
    ∀ t : ℝ, 0 ≤ t → H1CircleAssembly.TotalPotential commonU t ≤ commonM := by
  rcases h with ⟨hfinite, hray⟩
  apply global_of_tangent_envelopes
    (fun i => H1EnergyScalarBridge.offset + tangentA i) tangentB
  · intro i hi t hlo hhi
    have hbound := hfinite i hi t hlo hhi
    linarith
  · intro i hi
    have hbound := finite_left_certificate i hi
    dsimp [commonM]
    linarith
  · intro i hi
    have hbound := finite_right_certificate i hi
    dsimp [commonM]
    linarith
  · intro t ht
    have hbound := hray t ht
    linarith
  · have hbound := tail_certificate
    dsimp [commonM]
    linarith
  · exact tail_slope_certificate

end
end KTheta.TenObligations.O8
