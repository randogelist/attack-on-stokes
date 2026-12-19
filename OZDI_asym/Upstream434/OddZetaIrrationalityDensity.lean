/- Standalone source for openai/math at d8a83e95f2784780115951f4e26343f0de305676, Lean 4.34.1.
The shared lemmas match the native target. Only this entry point imports the upstream proof. -/
import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Order.Field

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Classical Topology

namespace OZDIAsym.HoffmanDensity

/-- Exact type of the upstream declaration, with π at none. -/
def PiOddIndependent : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3))

theorem site (h : PiOddIndependent) (j : ℕ) :
    Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ)) := by
  unfold PiOddIndependent at h
  have ht : Transcendental (algebraicClosure ℚ ℂ) (riemannZeta (2 * (j : ℂ) + 3)) :=
    h.transcendental (some j)
  have ht' := Transcendental.of_tower_top ℚ ht
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ht'

end OZDIAsym.HoffmanDensity

namespace OZDIAsym.OddDensity

/-- Count the actual odd values outside the image of ℚ in ℂ, starting with ζ(5). -/
def oddIrrCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun j : ℕ =>
    ∀ q : ℚ, riemannZeta ((2 * j + 3 : ℕ) : ℂ) ≠ (q : ℂ))).card

theorem count_full (ht : ∀ j : ℕ, Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ)))
    (N : ℕ) : oddIrrCount N = N := by
  have hn (j : ℕ) (q : ℚ) : riemannZeta ((2 * j + 3 : ℕ) : ℂ) ≠ (q : ℂ) := by
    intro he
    have h := ht j
    rw [he] at h
    exact h (isAlgebraic_ratCast ℚ q)
  unfold oddIrrCount
  rw [Finset.filter_true_of_mem (fun j _ => hn j), Nat.card_Icc]
  omega

theorem density_of_count_full (hc : ∀ N, oddIrrCount N = N) :
    Tendsto (fun N => (oddIrrCount N : ℝ) / N) atTop (𝓝 1) := by
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine hone.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [hc N, div_self hp.ne']

end OZDIAsym.OddDensity

open OZDIAsym.OddDensity

/-- The hypothesis here is the precise type of the upstream independence theorem. -/
theorem ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman
    (h : OZDIAsym.HoffmanDensity.PiOddIndependent) (N : ℕ) :
    oddIrrCount N = N :=
  count_full (OZDIAsym.HoffmanDensity.site h) N

theorem ODD_ZETA_IRRATIONALITY_DENSITY_ONE_of_hoffman
    (h : OZDIAsym.HoffmanDensity.PiOddIndependent) :
    Tendsto (fun N => (oddIrrCount N : ℝ) / N) atTop (𝓝 1) :=
  density_of_count_full (ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman h)

/-- Every odd argument in the prefix gives a value outside ℚ. -/
theorem ODD_ZETA_IRRATIONALITY_COUNT_unconditional (N : ℕ) :
    oddIrrCount N = N :=
  ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta N

/-- Natural density one for the uncentered odd zeta values. -/
theorem ODD_ZETA_IRRATIONALITY_DENSITY_ONE_unconditional :
    Tendsto (fun N => (oddIrrCount N : ℝ) / N) atTop (𝓝 1) :=
  density_of_count_full ODD_ZETA_IRRATIONALITY_COUNT_unconditional

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta
#print axioms ODD_ZETA_IRRATIONALITY_COUNT_unconditional
#print axioms ODD_ZETA_IRRATIONALITY_DENSITY_ONE_unconditional

end Secondgen.Admission

end
