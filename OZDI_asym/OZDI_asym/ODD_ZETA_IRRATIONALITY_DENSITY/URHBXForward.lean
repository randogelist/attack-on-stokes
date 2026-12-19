import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrincipalSpine

/-!
# BX-04. A one-way criterion from a lower bound for the resolvent gap

One fixed measure supplies a unit of mass at positive abscissa for each
marked off-line zero. Extra mass is allowed. Only eventual integrability
and a lower bound for the gap are used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory

structure ForwardReadout (Z : ℂ → Prop) (B R A : ℕ → ℝ) where
  divisor : Measure (ℝ × ℝ)
  grows : Tendsto B atTop atTop
  atom : ∀ s, Z s → s.re ≠ 1 / 2 →
    ∃ x y : ℝ, 0 < x ∧ 1 ≤ divisor.real {(x, y)}
  integrable : ∀ᶠ j in atTop, Integrable (axisKernel (B j)) divisor
  lower : ∀ᶠ j in atTop, (∫ p, axisKernel (B j) p ∂divisor) ≤ R j - A j

variable {Z : ℂ → Prop} {B R A : ℕ → ℝ}

/-- The existing exact readout supplies the weaker forward hypotheses. -/
def AxisReadout.toForward (W : AxisReadout Z B R A) : ForwardReadout Z B R A where
  divisor := W.divisor
  grows := W.grows
  atom := by
    intro s hs hne
    obtain ⟨y, hy⟩ := W.atom s hs hne
    exact ⟨|s.re - 1 / 2|, y, abs_pos.mpr (sub_ne_zero.mpr hne), hy⟩
  integrable := Eventually.of_forall W.integrable
  lower := Eventually.of_forall fun j => (W.gap j).symm.le

theorem ForwardReadout.eventual_excess (W : ForwardReadout Z B R A)
    {s : ℂ} (hs : Z s) (hne : s.re ≠ 1 / 2) :
    ∀ᶠ j in atTop, 1 < B j * (R j - A j) := by
  obtain ⟨x, y, hx, hm⟩ := W.atom s hs hne
  filter_upwards [W.grows.eventually (eventually_gt_atTop (x + y ^ 2 / x)),
    W.grows.eventually (eventually_gt_atTop (0 : ℝ)), W.integrable, W.lower]
    with j hj hpos hi hl
  exact (atom_lower_bound hx hm hj hi).trans_le (mul_le_mul_of_nonneg_left hl hpos.le)

/-- BX-04. Unboundedly many successes at the unit threshold exclude
every marked off-line zero. No support condition is needed. -/
theorem bx04_forward (W : ForwardReadout Z B R A)
    (h : ∃ᶠ j in atTop, B j * (R j - A j) ≤ 1) :
    ∀ s, Z s → s.re = (1 : ℝ) / 2 := by
  intro s hs
  by_contra hne
  obtain ⟨j, hj, hex⟩ := (h.and_eventually (W.eventual_excess hs hne)).exists
  exact (not_lt.mpr hj) hex

#print axioms AxisReadout.toForward
#print axioms ForwardReadout.eventual_excess
#print axioms bx04_forward

end Secondgen.Admission.OddURH

end
