import AHVRPNTChecks.GP4D.Spine.Radial
import Mathlib.Tactic.SimpRw
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! Four real Cartesian coordinates and the one-variable radial operator. -/

noncomputable section

open Filter
open scoped Topology

namespace AHVR.PrimeReconstruction.GP4D

/-- The line through y parallel to coordinate i, with parameter zero at y. -/
def axis4 (y : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) : Fin 4 → ℝ :=
  fun j => y j + if j = i then t else 0

/-- Sum of second derivatives along the four real coordinate lines. -/
def laplacian (g : (Fin 4 → ℝ) → ℂ) (y : Fin 4 → ℝ) : ℂ :=
  ∑ i : Fin 4, deriv (deriv (g ∘ axis4 y i)) 0

/-- The complex argument s + |y|²/4, with y real. -/
def radialPoint (s : ℂ) (y : Fin 4 → ℝ) : ℂ :=
  s + (∑ i : Fin 4, (y i : ℂ) ^ 2) / 4

def lift4 (s : ℂ) (f : ℂ → ℂ) (y : Fin 4 → ℝ) : ℂ :=
  f (radialPoint s y)

private def drift (z : ℂ) (a t : ℝ) : ℂ :=
  z + (((a : ℂ) + t) ^ 2 - (a : ℂ) ^ 2) / 4

private def speed (a t : ℝ) : ℂ :=
  ((a : ℂ) + t) / 2

private theorem radialPoint_axis4 (s : ℂ) (y : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    radialPoint s (axis4 y i t) = drift (radialPoint s y) (y i) t := by
  have he (j : Fin 4) :
      (axis4 y i t j : ℂ) ^ 2 = (y j : ℂ) ^ 2 +
        (if j = i then ((y i : ℂ) + t) ^ 2 - (y i : ℂ) ^ 2 else 0) := by
    by_cases h : j = i
    · subst j
      simp [axis4] <;> ring
    · simp [axis4, h]
  unfold radialPoint drift
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp <;> ring

private theorem drift_zero (z : ℂ) (a : ℝ) : drift z a 0 = z := by
  simp [drift]

private theorem coord_deriv (a t : ℝ) :
    HasDerivAt (fun u : ℝ => (a : ℂ) + u) 1 t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  exact h.const_add (a : ℂ)

private theorem speed_deriv (a t : ℝ) :
    HasDerivAt (speed a) ((1 : ℂ) / 2) t :=
  (coord_deriv a t).div_const 2

private theorem drift_deriv (z : ℂ) (a t : ℝ) :
    HasDerivAt (drift z a) (speed a t) t := by
  have h := ((((coord_deriv a t).fun_pow 2).sub_const ((a : ℂ) ^ 2)).div_const 4).const_add z
  have hval : (↑(2 : ℕ) * ((a : ℂ) + t) ^ ((2 : ℕ) - 1) * 1) / 4 = speed a t := by
    simp [speed] <;> ring
  rw [hval] at h
  exact h

private theorem analytic_drift {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (a : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), AnalyticAt ℂ f (drift z a t) := by
  have h : Tendsto (drift z a) (𝓝 0) (𝓝 z) := by
    simpa only [drift_zero] using (drift_deriv z a 0).continuousAt.tendsto
  exact h.eventually hf.eventually_analyticAt

private theorem second_along_axis {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (a : ℝ) :
    deriv (deriv (f ∘ drift z a)) 0 =
      (a : ℂ) ^ 2 * (deriv (deriv f) z / 4) + deriv f z / 2 := by
  have hnear := analytic_drift hf a
  have hder : deriv (f ∘ drift z a) =ᶠ[𝓝 (0 : ℝ)]
      (deriv f ∘ drift z a) * speed a := by
    filter_upwards [hnear] with t ht
    exact (ht.differentiableAt.hasDerivAt.comp t (drift_deriv z a t)).deriv
  have hf0 : AnalyticAt ℂ f (drift z a 0) := hnear.self_of_nhds
  have hdd := (hf0.deriv.differentiableAt.hasDerivAt.comp (0 : ℝ)
    (drift_deriv z a 0)).mul (speed_deriv a 0)
  rw [hder.deriv_eq, hdd.deriv]
  simp only [Function.comp_apply, drift_zero, speed, Complex.ofReal_zero, add_zero]
  ring

/-- The coefficient 2 comes from four contributions of 1/2. -/
theorem laplacian_lift4 (s : ℂ) (f : ℂ → ℂ) (y : Fin 4 → ℝ)
    (hf : AnalyticAt ℂ f (radialPoint s y)) :
    laplacian (lift4 s f) y = radial s f (radialPoint s y) := by
  have hline (i : Fin 4) : lift4 s f ∘ axis4 y i = f ∘ drift (radialPoint s y) (y i) := by
    funext t
    simp only [Function.comp_apply, lift4, radialPoint_axis4]
  unfold laplacian
  simp_rw [hline, second_along_axis hf]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold radial radialPoint
  simp only [Nat.cast_ofNat]
  ring

private theorem analytic_radial_pow (s : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (k : ℕ) : AnalyticAt ℂ ((radial s)^[k] f) z := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_radial s ih

/-- The induction holds at all points of analyticity. This supplies equality
of germs along each coordinate line before the next differentiation. -/
theorem laplacian_iterate_lift_at (s : ℂ) (f : ℂ → ℂ) (k : ℕ) (y : Fin 4 → ℝ)
    (hf : AnalyticAt ℂ f (radialPoint s y)) :
    (laplacian^[k] (lift4 s f)) y = ((radial s)^[k] f) (radialPoint s y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    refine Eq.trans ?_ (laplacian_lift4 s _ y (analytic_radial_pow s hf k))
    unfold laplacian
    refine Finset.sum_congr rfl ?_
    intro i _
    have he : (laplacian^[k] (lift4 s f)) ∘ axis4 y i =ᶠ[𝓝 (0 : ℝ)]
        lift4 s ((radial s)^[k] f) ∘ axis4 y i := by
      filter_upwards [analytic_drift hf (y i)] with t ht
      exact ih (axis4 y i t) (by rwa [radialPoint_axis4])
    exact he.deriv.deriv_eq

theorem laplacian_iterate_lift (s : ℂ) (f : ℂ → ℂ) (k : ℕ) (hf : AnalyticAt ℂ f s) :
    (laplacian^[k] (lift4 s f)) 0 = ((radial s)^[k] f) s := by
  have hzero : radialPoint s 0 = s := by simp [radialPoint]
  simpa only [hzero] using
    laplacian_iterate_lift_at s f k 0 (by rwa [hzero])

end AHVR.PrimeReconstruction.GP4D
