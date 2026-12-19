import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMovingAnchor

/-! Recover the moving-anchor readout from a centered zero divisor. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory
open scoped ENNReal

/-- The divisor and zero correspondence used by the Poisson–Lelong adapter
for one fixed family member. Coordinates are centered on Re(s) = 1/2. -/
structure CenteredDivisor (Z : ℂ → Prop) where
  F : ℂ → ℂ
  divisor : Measure (ℝ × ℝ)
  multiplicity : ℂ → ℕ
  atom_multiplicity : ∀ z : ℂ,
    divisor ({(z.re, z.im)} : Set (ℝ × ℝ)) = (multiplicity z : ℝ≥0∞)
  multiplicity_exact : ∀ z : ℂ, F z = 0 ↔ 0 < multiplicity z
  offzero_null : divisor {p : ℝ × ℝ | F (Complex.mk p.1 p.2) ≠ 0} = 0
  reflected_zero : ∀ z : ℂ, F z = 0 → F (Complex.mk (-z.re) z.im) = 0
  zero_readout : ∀ s : ℂ, Z s → F (Complex.mk (s.re - 1 / 2) s.im) = 0
  no_extra_zeros : ∀ z : ℂ, F z = 0 →
    ∃ s : ℂ, Z s ∧ z = Complex.mk (s.re - 1 / 2) s.im

variable {Z : ℂ → Prop}

/-- The natural multiplicity gives a finite atom of real mass at least one. -/
theorem CenteredDivisor.real_atom (W : CenteredDivisor Z) (z : ℂ) (hz : W.F z = 0) :
    1 ≤ W.divisor.real {(z.re, z.im)} := by
  rw [measureReal_def, W.atom_multiplicity z, ENNReal.toReal_natCast]
  have hm : 1 ≤ W.multiplicity z := (W.multiplicity_exact z).mp hz
  exact_mod_cast hm

/-- Reflection gives the atom at the absolute centered abscissa, without
changing the imaginary coordinate. -/
theorem CenteredDivisor.atom (W : CenteredDivisor Z) (s : ℂ) (hs : Z s) :
    1 ≤ W.divisor.real {(|s.re - 1 / 2|, s.im)} := by
  have hz := W.zero_readout s hs
  rcases le_total 0 (s.re - 1 / 2) with h | h
  · rw [abs_of_nonneg h]
    exact W.real_atom _ hz
  · rw [abs_of_nonpos h]
    exact W.real_atom _ (W.reflected_zero _ hz)

theorem CenteredDivisor.support (W : CenteredDivisor Z) :
    ∀ᵐ p ∂W.divisor, ∃ s, Z s ∧ p.1 = s.re - 1 / 2 := by
  have hz : ∀ᵐ p ∂W.divisor, W.F (Complex.mk p.1 p.2) = 0 :=
    ae_iff.mpr W.offzero_null
  filter_upwards [hz] with p hp
  obtain ⟨s, hs, he⟩ := W.no_extra_zeros _ hp
  exact ⟨s, hs, congrArg Complex.re he⟩

/-- The remaining inputs concern the anchors and the arithmetic gap. -/
def CenteredDivisor.readout (W : CenteredDivisor Z) {B full arithmetic : ℕ → ℝ}
    (grows : Tendsto B atTop atTop)
    (integrable : ∀ j, Integrable (axisKernel (B j)) W.divisor)
    (gap : ∀ j, full j - arithmetic j = ∫ p, axisKernel (B j) p ∂W.divisor) :
    AxisReadout Z B full arithmetic where
  divisor := W.divisor
  grows := grows
  atom := fun s hs _ => ⟨s.im, W.atom s hs⟩
  support := W.support
  integrable := integrable
  gap := gap

#print axioms CenteredDivisor.real_atom
#print axioms CenteredDivisor.atom
#print axioms CenteredDivisor.support
#print axioms CenteredDivisor.readout

end Secondgen.Admission.OddURH

end
