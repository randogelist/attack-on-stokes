import Ramanujanse.T3Liouville.WindowApprox.main

/-! Restart at a fixed spherical cutoff. The matching condition concerns
only the projected coefficients at the restart time. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular

namespace T3Liouville.R89

private theorem shift_equation {f : ℝ → ℂ} {v : ℂ} {s r : ℝ} (hs : 0 ≤ s)
    (hf : HasDerivWithinAt f v (Ici 0) (r + s)) :
    HasDerivWithinAt (fun x => f (x + s)) v (Ici 0) r := by
  have hd : HasDerivWithinAt (fun x : ℝ => x + s) 1 (Ici 0) r :=
    ((hasDerivAt_id' r).add_const s).hasDerivWithinAt
  have hm : MapsTo (fun x : ℝ => x + s) (Ici 0) (Ici 0) :=
    fun _ hx => add_nonneg hx hs
  simpa only [Function.comp_def, one_smul] using
    HasDerivWithinAt.scomp (h := fun x : ℝ => x + s) r hf hd hm

/-- Time translation preserves the projected equation, including the
one-sided derivative at the new initial time. The datum b supplies its
own Fourier integrability and the matching initial coefficients. -/
private def shiftedSolution (ν : ℝ) (hν : 0 < ν) (a b : SmoothDatum) (n : ℕ)
    {s : ℝ} (hs : 0 ≤ s) (hx : state ν hν b n 0 = state ν hν a n s) :
    GalerkinSolution ν b.val (n + 1) where
  coeff := fun r => state ν hν a n (r + s)
  coefficient_continuous := fun k i =>
    ((canonicalFamily ν hν a n).coefficient_continuous k i).comp
      (f := fun r : ℝ => r + s) (continuous_id.add continuous_const).continuousOn
      (fun _ hr => add_nonneg hr hs)
  mode_support := fun r hr =>
    (canonicalFamily ν hν a n).mode_support (r + s) (add_nonneg hr hs)
  real_symmetry := fun r hr =>
    (canonicalFamily ν hν a n).real_symmetry (r + s) (add_nonneg hr hs)
  solenoidal := fun r hr =>
    (canonicalFamily ν hν a n).solenoidal (r + s) (add_nonneg hr hs)
  initial_integrable := (canonicalFamily ν hν b n).initial_integrable
  initial := by
    intro k i
    change state ν hν a n (0 + s) k i = _
    rw [zero_add, ← hx]
    exact (canonicalFamily ν hν b n).initial k i
  equation := fun r hr k hk i =>
    shift_equation (r := r) hs
      ((canonicalFamily ν hν a n).equation (r + s) (add_nonneg hr hs) k hk i)

theorem state_restart (ν : ℝ) (hν : 0 < ν) (a b : SmoothDatum) (n : ℕ)
    {s : ℝ} (hs : 0 ≤ s) (hx : state ν hν b n 0 = state ν hν a n s)
    (r : ℝ) (hr : 0 ≤ r) :
    state ν hν b n r = state ν hν a n (r + s) :=
  canonicalGalerkinSolution_unique ν hν b.val b.property (n + 1)
    (shiftedSolution ν hν a b n hs hx) (show r ∈ Ici (0 : ℝ) from hr)

/-- At any nonnegative restart time the payment accumulated so far plus
the new payment equals the original payment at the full horizon. -/
theorem paid_split (ν : ℝ) (hν : 0 < ν) (a b : SmoothDatum) (n : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : state ν hν b n 0 = state ν hν a n s) :
    paid ν hν a n t = paid ν hν a n s + paid ν hν b n (t - s) := by
  let d : ℝ → ℝ := fun r => paid ν hν a n (r + s) - paid ν hν b n r
  have hc : ContinuousOn d (Icc 0 (t - s)) := by
    have ha : ContinuousOn (fun r => paid ν hν a n (r + s)) (Ici 0) :=
      (paid_continuous ν hν a n).comp (f := fun r : ℝ => r + s)
        (continuous_id.add continuous_const).continuousOn (fun _ hr => add_nonneg hr hs)
    exact (ha.sub (paid_continuous ν hν b n)).mono (fun _ hr => hr.1)
  have hd : ∀ r ∈ Ioo (0 : ℝ) (t - s), HasDerivAt d 0 r := by
    intro r hr
    have he : canonicalD ν hν b n r = canonicalD ν hν a n (r + s) :=
      congrArg (coefficientDissipation (n + 1)) (state_restart ν hν a b n hs hx r hr.1.le)
    have ha := HasDerivAt.comp_add_const r s
      (paid_deriv ν hν a n (r + s) (add_pos_of_pos_of_nonneg hr.1 hs))
    have hb := paid_deriv ν hν b n r hr.1
    rw [he] at hb
    have hdiff := ha.sub hb
    rw [sub_self] at hdiff
    exact hdiff
  have hconst : d (t - s) = d 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun _ : ℝ => (0 : ℝ)) (sub_nonneg.mpr hst) hc hd intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    exact sub_eq_zero.mp hint.symm
  apply sub_eq_iff_eq_add.mp
  simpa only [d, sub_add_cancel, zero_add, paid_zero, sub_zero] using hconst

end T3Liouville.R89
end
