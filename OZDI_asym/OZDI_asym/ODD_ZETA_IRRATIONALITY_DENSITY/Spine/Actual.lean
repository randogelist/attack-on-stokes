import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Order.Field

/-! Natural density of the uncentered values from pointwise transcendence. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

open Filter
open scoped Classical Topology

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

end Secondgen.Admission.OZDIAsym.OddDensity

end
