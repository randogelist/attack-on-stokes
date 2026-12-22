import URHCXSpine.Spine.Basic
import URHCXSpine.Spine.Sampling
import Lib.Analytic.Landau.PolarLandau

/-!
The Mellin multiplier of the signed primitive is 1/(4s+5). Only the
residues on the right are prescribed. The imported IsPolar interface
requires a global continuation, stronger than the local paper argument.
-/

set_option autoImplicit false
noncomputable section
namespace URHCXSpine

def residue (B F : Row) (z : ℂ) : ℂ :=
  ((F.mult z : ℂ) - (B.mult z : ℂ)) / (2 * z * (z + 1) * (4 * z + 5))

/-- Analytic data for the realized pair. The sign of the real residues
and the arithmetic upper bound are both derived separately. -/
structure PairData (B F : Row) : Prop where
  quad : Quadrature (diff B F)
  mellin : ∃ r : ℂ → ℂ, IsPolar (laplaceInput (diff B F)) r ∧
    ∀ z : ℂ, 1 / 2 < z.re → r z = residue B F z

private theorem residue_nonneg {B F : Row} (old : B.Clear)
    {x : ℝ} (hx : 1 / 2 < x) : 0 ≤ (residue B F (x : ℂ)).re := by
  have xp : 0 < x := by linarith
  have zero := old.mult_zero (z := (x : ℂ)) (by rw [Complex.ofReal_re]; exact hx)
  have he : residue B F (x : ℂ) =
      (((F.mult (x : ℂ) : ℝ) / (2 * x * (x + 1) * (4 * x + 5)) : ℝ) : ℂ) := by
    simp [residue, zero]
  rw [he, Complex.ofReal_re]
  positivity

private theorem denominator_ne {z : ℂ} (hz : 1 / 2 < z.re) :
    (2 : ℂ) * z * (z + 1) * (4 * z + 5) ≠ 0 := by
  have h0 : z ≠ 0 := by
    intro e
    rw [e, Complex.zero_re] at hz
    linarith
  have h1 : z + 1 ≠ 0 := by
    intro e
    have er := congrArg Complex.re e
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at er
    linarith
  have h2 : 4 * z + 5 ≠ 0 := by
    intro e
    have er := congrArg Complex.re e
    norm_num [Complex.add_re, Complex.mul_re] at er
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) h1) h2

/-- All later analytic transfers use this theorem. The previously
established row removes cancellation in the residue at the proposed zero. -/
theorem transfer {B F : Row} (old : B.Clear) (pair : PairData B F)
    (test : SignedBound (diff B F)) : F.Clear := by
  obtain ⟨r, polar, formula⟩ := pair.mellin
  apply Row.clear_of_mult
  intro z hz
  let β := (1 / 2 + z.re) / 2
  have hb : 1 / 2 < β := by dsimp [β]; linarith
  have hbz : β < z.re := by dsimp [β]; linarith
  have hreal : ∀ x : ℝ, β < x → 0 ≤ (r (x : ℂ)).re := by
    intro x hx
    have h : 1 / 2 < x := hb.trans hx
    rw [formula (x : ℂ) (by rw [Complex.ofReal_re]; exact h)]
    exact residue_nonneg old h
  have hres : r z = 0 :=
    polar.landau (β := β) (by linarith) hreal (laplace_bound pair.quad test hb) hbz
  rw [formula z hz, residue] at hres
  have num := (div_eq_zero_iff.mp hres).resolve_right (denominator_ne hz)
  simpa [old.mult_zero hz] using num

end URHCXSpine
end
