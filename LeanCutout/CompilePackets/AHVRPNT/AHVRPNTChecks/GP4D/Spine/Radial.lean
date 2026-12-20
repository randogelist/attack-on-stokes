import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! The radial differential operator with the center held fixed.
All derivative identities below are local at a point of analyticity. -/

noncomputable section
open Filter
open scoped Topology

namespace AHVR.PrimeReconstruction.GP4D

/-- On the profile z = s + |y|²/4, the four-dimensional Laplacian acts this way. -/
def radial (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z - s) * deriv (deriv f) z + 2 * deriv f z

theorem analyticAt_radial (s : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (radial s f) z := by
  have hid : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have hs : AnalyticAt ℂ (fun _ : ℂ => s) z := analyticAt_const
  have h2 : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) z := analyticAt_const
  exact ((hid.sub hs).mul hf.deriv.deriv).add (h2.mul hf.deriv)

private theorem analyticJet {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- Differentiating the radial operator n times increases the first-order
coefficient from 2 to n+2. The term multiplied by z-s vanishes only at the center. -/
theorem jet_radial (s : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    iteratedDeriv n (radial s f) z =
      (z - s) * iteratedDeriv (n + 2) f z + ((n : ℂ) + 2) * iteratedDeriv (n + 1) f z := by
  induction n generalizing z with
  | zero =>
    have h2 : iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) := iteratedDeriv_succ (n := 1)
    simp [radial, h2]
  | succ n ih =>
    let g : ℂ → ℂ := fun w =>
      (w - s) * iteratedDeriv (n + 2) f w + ((n : ℂ) + 2) * iteratedDeriv (n + 1) f w
    have he : iteratedDeriv n (radial s f) =ᶠ[𝓝 z] g := by
      filter_upwards [hf.eventually_analyticAt] with w hw
      exact ih (z := w) hw
    have d (j : ℕ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f z) z := by
      rw [iteratedDeriv_succ]
      exact (analyticJet hf j).differentiableAt.hasDerivAt
    have hd : HasDerivAt g
        (1 * iteratedDeriv (n + 2) f z + (z - s) * iteratedDeriv (n + 3) f z +
          ((n : ℂ) + 2) * iteratedDeriv (n + 2) f z) z :=
      (((hasDerivAt_id' z).sub_const s).mul (d (n + 2))).add
        ((d (n + 1)).const_mul ((n : ℂ) + 2))
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv]
    change _ = (z - s) * iteratedDeriv (n + 3) f z +
      (((n + 1 : ℕ) : ℂ) + 2) * iteratedDeriv (n + 2) f z
    push_cast
    ring

/-- The factor (k+1)! follows from the iteration, including k = 0. -/
theorem radial_iterate_center {s : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f s) (k : ℕ) :
    ((radial s)^[k] f) s = ((k + 1).factorial : ℂ) * iteratedDeriv k f s := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (f := radial s f) (analyticAt_radial s hf),
      jet_radial s hf k,
      Nat.factorial_succ (k + 1)]
    push_cast
    ring

end AHVR.PrimeReconstruction.GP4D
