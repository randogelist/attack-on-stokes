import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Kernel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.Arithmetic

/-!
# Finite complex superpositions

Support is indexed by Fin d. Only inversion and strict positivity require
the prime list to be injective. The whole list is used at every time.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open Secondgen.Admission.OddURH.RadialHeat MeasureTheory

variable {d : ℕ}

def heatTerm (p : Nat.Primes) (z : ℂ) (t : ℝ) : ℂ :=
  z * (amplitude p : ℂ) * (kernel t (radius p) : ℂ)

def momentTerm (p : Nat.Primes) (z : ℂ) (n : ℕ) : ℂ :=
  z * (weight p : ℂ) * (node p : ℂ) ^ n

def primeHeat (p : Fin d → Nat.Primes) (c : Fin d → ℂ) (t : ℝ) : ℂ :=
  ∑ i, heatTerm (p i) (c i) t

theorem primeMoment_expand (p : Fin d → Nat.Primes) (c : Fin d → ℂ) (n : ℕ) :
    primeMoment p c n = ∑ i, momentTerm (p i) (c i) n := rfl

/-- Scalar extension in the restricted measure, including integrability. -/
theorem lift_integral {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) (z : ℂ) :
    IntegrableOn (fun t => z * (f t : ℂ)) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, z * (f t : ℂ)) = z * ((∫ t : ℝ in Set.Ioi 0, f t) : ℂ) := by
  have hc : Integrable (fun t => (f t : ℂ)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Integrable.ofReal (𝕜 := ℂ) hf
  exact ⟨hc.const_mul z, by rw [integral_const_mul, integral_complex_ofReal]⟩

end PrimeRadialHeatIsometry

end
