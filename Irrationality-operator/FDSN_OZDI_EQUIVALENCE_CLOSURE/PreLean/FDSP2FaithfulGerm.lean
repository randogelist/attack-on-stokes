import FDSP2_HYPERTRANSCENDENCE.Spine.Realization
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# FDSP2 faithful germ realization

This module isolates exactly what FDSP2 proves:
Dirichlet-series realization is faithful on arithmetic functions
whose L-series converge on the right-half-plane filter, and it
reflects polynomial relations between arithmetic rows and their
right-half-plane germs.

This is NOT point specialization at s=0.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

variable {ι : Type*}

/-- Polynomial relations are preserved and reflected by the
faithful Dirichlet-series germ realization. -/
theorem series_polynomial_relation_iff
    (f : ι → ArithmeticFunction ℂ)
    (hf : ∀ i, ConvergesRight (f i))
    (P : MvPolynomial ι ℂ) :
    MvPolynomial.aeval f P = 0
      ↔ MvPolynomial.aeval (series ∘ f) P = 0 := by
  obtain ⟨hconv, hseries⟩ := series_aeval f hf P
  constructor
  · intro h
    have hz : series (MvPolynomial.aeval f P) = 0 :=
      (series_zero_iff hconv).2 h
    rw [hseries] at hz
    exact hz
  · intro h
    apply (series_zero_iff hconv).1
    rw [hseries, h]

/-- Faithfulness of the Dirichlet-series map on the subdomain of
arithmetic functions whose L-series converge on the right-half-plane
filter. -/
theorem series_injective_on_convergent
    (f g : ArithmeticFunction ℂ)
    (hf : ConvergesRight f) (hg : ConvergesRight g)
    (hfg : series f = series g) :
    f = g := by
  have hsub : ConvergesRight (f - g) :=
    (hf.and hg).mono fun _ h => h.1.sub h.2
  have hfg_eventually :
      ∀ᶠ s in rightHalf, LSeries f s = LSeries g s :=
    (germ_eq_iff _ _).mp hfg
  have hz : series (f - g) = 0 := by
    change germ (LSeries (f - g)) = 0
    apply (germ_eq_iff _ _).mpr
    filter_upwards [hfg_eventually, hf, hg] with s hfgs hfs hgs
    rw [LSeries_sub hfs hgs, hfgs]
    simp
  have hzero : f - g = 0 := (series_zero_iff hsub).1 hz
  exact sub_eq_zero.mp hzero

end NumberTheory.FrontdoorSpecialisation2.Hyper
