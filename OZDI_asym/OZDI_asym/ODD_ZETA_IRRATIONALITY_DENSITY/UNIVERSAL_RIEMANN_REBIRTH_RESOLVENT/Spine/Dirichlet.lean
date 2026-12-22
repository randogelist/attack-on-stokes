import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT.Spine.Defect
import DirichletGRH.Statement

/-!
# Primitive Dirichlet specialization

Only the zero imaginary translate is used. A primitive factor carries a
positive modulus, a character and its primitivity proof. In conductor one
the project completion is the entire Riemann xi.
-/

set_option autoImplicit false
noncomputable section

namespace UniversalRR

open LanglandsAssembly TheEndOfRH
open Secondgen.Admission.OddURH Secondgen.Admission.OddURH.GrandReadout

variable (d : PrimitiveDirichletFactor)

/-- The native entire completion, including the conductor and pole correction. -/
def xi : ℂ → ℂ :=
  letI : NeZero d.modulus := d.nonzero
  LanglandsAssembly.AHVRPNTSharpCutoff.completion d.character

/-- All centered zeros of the actual completion normalized at 3. -/
abbrev centeredData := (Primitive.object d 0).completion

theorem value_eq_xi : (Primitive.object d 0).value = xi d := by
  funext s
  change WX01.twistedCompletion d 0 s = xi d s
  simp [WX01.twistedCompletion, WX01.twistPoint, xi]

theorem centeredData_eq (z : ℂ) :
    (centeredData d).H z = xi d (1/2 + z) / xi d 3 := by
  change (Primitive.object d 0).value (1/2 + z) / (Primitive.object d 0).value 3 = _
  rw [value_eq_xi]

/-- The normalization by xi(3) drops out before taking the real part. -/
theorem full_eq_xi (a : ℝ) :
    (centeredData d).rrFull a =
      (deriv (xi d) (1/2 + (a : ℂ)) / xi d (1/2 + (a : ℂ))).re := by
  rw [(Primitive.object d 0).rr_full_eq a, value_eq_xi]

theorem xi_nonzero (a : ℝ) (ha : 1/2 < a) : xi d (1/2 + (a : ℂ)) ≠ 0 := by
  rw [← value_eq_xi]
  exact (Primitive.object d 0).nonzero (Completed.rr_right a ha)

/-- Dχ(a) is defined by the logarithmic derivative minus the critical sum.
The mass of a centered root is its analytic order, including at the origin. -/
def defect (a : ℝ) : ℝ :=
  (deriv (xi d) (1/2 + (a : ℂ)) / xi d (1/2 + (a : ℂ))).re -
    (centeredData d).rrCritical a

theorem defect_eq (a : ℝ) : defect d a = (centeredData d).rrDefect a := by
  unfold defect Completion.rrDefect
  rw [full_eq_xi]

theorem full_expansion (a : ℝ) (ha : 1/2 < a) :
    HasSum ((centeredData d).rrPole a) ((centeredData d).rrFull a) :=
  (Primitive.object d 0).rr_expansion (Primitive.order d 0) a ha

theorem critical_summable (a : ℝ) (ha : 1/2 < a) :
    Summable ((centeredData d).rrLine a) :=
  (centeredData d).rr_line_summable a ha (full_expansion d a ha)

/-- The defect is exactly the convergent off-line series. -/
theorem off_hasSum (a : ℝ) (ha : 1/2 < a) :
    HasSum ((centeredData d).rrOff a) (defect d a) := by
  rw [defect_eq]
  exact (centeredData d).rr_off_hasSum a ha (full_expansion d a ha)

theorem defect_nonneg (a : ℝ) (ha : 1/2 < a) : 0 ≤ defect d a := by
  rw [← (off_hasSum d a ha).tsum_eq]
  exact tsum_nonneg ((centeredData d).rr_off_nonneg a ha)

theorem lower_bound (a : ℝ) (ha : 1/2 < a)
    (i : (centeredData d).Root) (hi : i.val.re ≠ 0) :
    0 < (centeredData d).rrPole a i ∧ (centeredData d).rrPole a i ≤ defect d a := by
  rw [defect_eq]
  exact (centeredData d).rr_witness a ha (full_expansion d a ha) i hi

/-- A characterwise criterion with the literal L-function on the left. -/
theorem character_iff (a : ℝ) (ha : 1/2 < a) :
    (∀ s : ℂ, 0 < s.re → s.re < 1 → d.value s = 0 → s.re = (1:ℝ)/2) ↔
      defect d a = 0 := by
  rw [defect_eq]
  refine Iff.trans ?_ ((Primitive.object d 0).rr_iff (Primitive.order d 0) a ha)
  constructor
  · intro h s hs
    change InCriticalStrip s ∧ WX01.twistedCompletion d 0 s = 0 at hs
    have hz := (WX01.twistedCompletion_zero_iff d 0 hs.1).mp hs.2
    exact h s hs.1.1 hs.1.2 (by simpa [WX01.twistPoint] using hz)
  · intro h s h0 h1 hz
    have hs : InCriticalStrip s := ⟨h0, h1⟩
    apply h s
    refine ⟨hs, (WX01.twistedCompletion_zero_iff d 0 hs).mpr ?_⟩
    simpa [WX01.twistPoint] using hz

/-- The same criterion at any two allowed shifts, even for one character. -/
theorem shift_iff (a b : ℝ) (ha : 1/2 < a) (hb : 1/2 < b) :
    defect d a = 0 ↔ defect d b = 0 :=
  (character_iff d a ha).symm.trans (character_iff d b hb)

end UniversalRR
end
