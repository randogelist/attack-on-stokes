-- QQRH excerpt with scoped dependencies and only the supporting results used here.
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex

namespace RHNative

def ZetaZeroFreeRightStrip : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

/-- The functional equation reflects every nontrivial zero to a zero at 1 - s.
Nonvanishing on the boundary Re(s) = 1 is supplied by Mathlib. -/
theorem riemannHypothesis_of_zeroFreeRightStrip
    (h : ZetaZeroFreeRightStrip) : _root_.RiemannHypothesis := by
  have halfPlane (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) : riemannZeta s ≠ 0 := by
    rcases lt_or_ge s.re 1 with hlt | hge
    · exact h s hs hlt
    · exact riemannZeta_ne_zero_of_one_le_re hge
  intro s hz htriv hsOne
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        simpa only [Nat.cast_succ, neg_mul] using hn
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    simpa only [zero_mul] using (div_eq_iff hGamma).mp hz
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun hright => halfPlane s hright hz
  · apply le_of_not_gt
    intro hleft
    exact halfPlane (1 - s) (by
      rw [Complex.sub_re, Complex.one_re]
      linarith) hreflect

end RHNative
