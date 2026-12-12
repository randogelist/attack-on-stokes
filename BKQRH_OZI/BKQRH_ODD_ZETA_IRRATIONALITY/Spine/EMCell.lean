import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMEdge
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMHolomorphic

/-!
# Euler–Maclaurin on one unit interval

Inside (N, N+1) the periodic Bernoulli polynomial is its polynomial
representative translated by N. At the endpoints we only need continuity
of the primitive. This lets us integrate the interior derivative directly.
-/

noncomputable section
namespace BKQ
open MeasureTheory Set

private theorem emPoly_on_cell (N : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (N : ℝ) ((N : ℝ) + 1)) :
    (emPoly 12).eval ((x : ℂ) - (N : ℂ)) =
      (emB12 (Int.fract x) : ℂ) / ((12 : ℕ).factorial : ℂ) := by
  have hfloor : ⌊x⌋ = (N : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨hx.1.le, hx.2⟩
  have hf : Int.fract x = x - (N : ℝ) := by
    rw [Int.fract, hfloor, Int.cast_natCast]
  simpa only [hf, Complex.ofReal_sub, Complex.ofReal_natCast] using
    emPoly_last (Int.fract x)

theorem emAt_step (w : ℂ) (hw : 1 < w.re) (N : ℕ) (hN : 16 ≤ N) :
    emAt w (N + 1) - emAt w N =
      -(emRising w 12 / ((12 : ℕ).factorial : ℂ)) *
        ∫ x : ℝ in (N : ℝ)..((N : ℝ) + 1), emIntegrand w x := by
  have hne : w ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hw
    exact (lt_irrefl _ hw)
  have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : (0 : ℝ) < (N : ℝ) := by linarith
  have hle : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hi : IntervalIntegrable (emIntegrand w) volume (N : ℝ) ((N : ℝ) + 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
    exact (emIntegrand_int w (by linarith)).mono_set fun _ hx => h16.trans_lt hx.1
  rw [← emPrim_step w N (by omega), ← intervalIntegral.integral_const_mul]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := emPrim w N 12)
    (f' := fun x => -(emRising w 12 / ((12 : ℕ).factorial : ℂ)) * emIntegrand w x)
    hle ?_ ?_ (hi.const_mul _)
  · intro x hx
    exact (emPrim_deriv w hne N 12 le_rfl x (hp.trans_le hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    have hd := emPrim_deriv w hne N 12 le_rfl x (hp.trans hx.1)
    rw [emPoly_on_cell N hx, show ((12 : ℕ) : ℂ) = 12 by norm_num] at hd
    refine hd.congr_deriv ?_
    unfold emIntegrand
    ring

end BKQ
end
