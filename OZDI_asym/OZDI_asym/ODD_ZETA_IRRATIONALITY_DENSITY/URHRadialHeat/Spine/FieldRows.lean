import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Reading
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Oscillator
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHClassDeficit.Spine.Characters
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHClassDeficit.Spine.Rows
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaces

/-!
The difference row is available for any specified pair of fields.
A power-class interpretation requires a separate splitting law.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

open NumberField WX02.ClassTest WX03.Descent ClassDeficit

variable (H T : Type) [Field H] [NumberField H] [Field T] [NumberField T]

def contrast (p : Nat.Primes) : ℝ := (primeCount H p : ℝ) - (primeCount T p : ℝ)

theorem source_eq (p : Nat.Primes) :
    source (contrast H T) p = weight H T p.val / Real.sqrt (p.val : ℝ) := by
  rw [source, contrast, weight_prime, mul_comm]

theorem count_le (p : Nat.Primes) : (primeCount H p : ℝ) ≤ (Module.finrank ℚ H : ℝ) := by
  have hh : ‖fieldRow H p.val‖ ≤ (Module.finrank ℚ H : ℝ) :=
    WX01.PlaceLog.coeff_le (a := fun _ : WX02.Place H => (1 : ℂ))
      (fun _ => by simp) p.val
  rw [row_prime H p] at hh
  have he := (Complex.abs_re_le_norm (primeCount H p : ℂ)).trans hh
  simpa only [Complex.natCast_re, abs_of_nonneg (Nat.cast_nonneg _)] using he

theorem contrast_bound (p : Nat.Primes) :
    |contrast H T p| ≤ (Module.finrank ℚ H : ℝ) + (Module.finrank ℚ T : ℝ) := by
  unfold contrast
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact add_le_add (count_le H p) (count_le T p)

theorem source_pairing (k : ℕ) (s : Finset Nat.Primes) :
    -5 * (∑ p ∈ s, source (contrast H T) p * dressed (laguerreOne k) (radius p ^ 2)) =
    -5 * (∑ p ∈ s, weight H T p.val / (p.val : ℝ)^3 *
      laguerreOne k (5 * Real.log (p.val : ℝ))) := by
  apply congrArg (fun z : ℝ => -5 * z)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [source_eq, radius_sq, dressed]
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
  calc
    _ = weight H T p.val * (Real.exp (-(5 * Real.log (p.val : ℝ)) / 2) /
          Real.sqrt (p.val : ℝ)) * laguerreOne k (5 * Real.log (p.val : ℝ)) := by ring
    _ = _ := by rw [log_shell_factor hp] <;> ring

variable (ℓ : ℕ)

/-- Section 100.1, expressed using only the base field. -/
def classContrast (p : Nat.Primes) : ℝ :=
  (classIndex T ℓ : ℝ) * (powerCount T ℓ p.val : ℝ) - (primeCount T p : ℝ)

theorem classContrast_eq_characters (p : Nat.Primes) :
    classContrast T ℓ p = (∑ χ ∈ ClassDeficit.nontrivial T ℓ, coefficient χ p.val).re := by
  rw [prime_character_sum]
  simp [classContrast, Complex.mul_re]

theorem contrast_of_counts (counts : ∀ p : Nat.Primes,
    primeCount H p = classIndex T ℓ * powerCount T ℓ p.val) :
    contrast H T = classContrast T ℓ := by
  funext p
  rw [contrast, classContrast, counts p, Nat.cast_mul]

theorem classContrast_of_coprime (h : (Nat.card (ClassGroup (𝓞 T))).Coprime ℓ) :
    classContrast T ℓ = 0 := by
  funext p
  simp only [classContrast_eq_characters, prime_character_sum_of_index_one T ℓ
    (index_one_of_coprime T ℓ h), Complex.zero_re, Pi.zero_apply]

#print axioms source_eq
#print axioms contrast_bound
#print axioms source_pairing
#print axioms classContrast_eq_characters

end Secondgen.Admission.OddURH.RadialHeat

end
