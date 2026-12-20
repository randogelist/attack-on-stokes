import FRONTIER_PRIME.Euler.IdealMoments
import FRONTIER_PRIME.Euler.GammaMoments
import FRONTIER_PRIME.Euler.MomentProduct
import FRONTIER_PRIME.Expanded

/-! Positive moment representation of the completed Dedekind zeta function
before multiplication by s(s-1). The coefficients are the ideal counts and
the Gamma factors retain the real and complex places separately. -/

namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false
noncomputable section

def archExponent (r c : ℕ) (δ : ℝ) : ℝ :=
  δ / 2 - (r : ℝ) / 2 * Real.log Real.pi - (c : ℝ) * Real.log (2 * Real.pi)

def dedekindMoment (K : Type) [Field K] [NumberField K]
    (r c : ℕ) (δ x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * (archExponent r c δ : ℂ)) *
    Complex.Gamma ((x : ℂ) / 2) ^ r * Complex.Gamma (x : ℂ) ^ c *
    NumberField.dedekindZeta K x

theorem completed_real_eq (K : Type) [Field K] [NumberField K]
    (r c : ℕ) (δ x : ℝ) :
    completed r c δ (NumberField.dedekindZeta K) x =
      (x : ℂ) * ((x : ℂ) - 1) * dedekindMoment K r c δ x := by
  unfold completed dedekindMoment archExponent
  push_cast
  ring

theorem dedekind_moments (K : Type) [Field K] [NumberField K]
    (r c : ℕ) (δ : ℝ) : MomentLaw (dedekindMoment K r c δ) := by
  have hh : MomentLaw (fun x : ℝ => Complex.Gamma ((x : ℂ) / 2)) := by
    have e : (fun x : ℝ => Complex.Gamma ((((1 / 2 : ℝ) * x : ℝ) : ℂ))) =
        (fun x : ℝ => Complex.Gamma ((x : ℂ) / 2)) := by
      funext x
      congr 1
      push_cast
      ring
    rw [← e]
    exact gamma_moments _ (by norm_num)
  have hc : MomentLaw (fun x : ℝ => Complex.Gamma (x : ℂ)) := by
    simpa only [one_mul] using gamma_moments 1 one_pos
  exact (((exp_moments (archExponent r c δ)).mul (hh.pow r)).mul (hc.pow c)).mul
    (ideal_moments K)

def idealGammaMeasure (K : Type) [Field K] [NumberField K]
    (r c : ℕ) (δ : ℝ) : Measure ℝ :=
  Classical.choose (dedekind_moments K r c δ)

theorem idealGamma_spec (K : Type) [Field K] [NumberField K] (r c : ℕ) (δ : ℝ)
    (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => Real.exp (x * t)) (idealGammaMeasure K r c δ) ∧
    ((∫ t : ℝ, Real.exp (x * t) ∂(idealGammaMeasure K r c δ) : ℝ) : ℂ) =
      dedekindMoment K r c δ x :=
  (Classical.choose_spec (dedekind_moments K r c δ)).2 x hx

end
end FrontierPrime.Expanded
