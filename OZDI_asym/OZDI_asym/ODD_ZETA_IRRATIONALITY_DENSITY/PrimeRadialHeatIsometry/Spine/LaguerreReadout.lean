import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.PrimeHeat
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.ShellMoment

/-! # BX-01. Reading the moments of a finite prime signal. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open Secondgen.Admission.OddURH.RadialHeat MeasureTheory

variable {d : ℕ}

def testProfile (n : ℕ) (t : ℝ) : ℝ := Real.exp (-t) * laguerreOne n (2 * t)

def readout (u : ℝ → ℂ) (n : ℕ) : ℂ :=
  (4 * (n.factorial : ℂ)) * ∫ t : ℝ in Set.Ioi 0, u t * (testProfile n t : ℂ)

theorem shell_readout (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    4 * (n.factorial : ℝ) * (∫ t : ℝ in Set.Ioi 0, kernel t y * testProfile n t) =
      Real.exp (-(y / 2)) * (-(y / 2)) ^ n := by
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  simp only [testProfile, ← mul_assoc]
  rw [(shell_moment n hy).2, mul_div_cancel₀ _ (by positivity : 4 * (n.factorial : ℝ) ≠ 0)]

private theorem readout_term (p : Nat.Primes) (z : ℂ) (n : ℕ) :
    IntegrableOn (fun t => heatTerm p z t * (testProfile n t : ℂ)) (Set.Ioi 0) ∧
      readout (heatTerm p z) n = momentTerm p z n := by
  let f : ℝ → ℝ := fun t => kernel t (radius p) * testProfile n t
  have hi : IntegrableOn f (Set.Ioi 0) := by
    simpa only [f, testProfile, ← mul_assoc] using (shell_moment n (radius_nonneg p)).1
  have he : (fun t => heatTerm p z t * (testProfile n t : ℂ)) =
      fun t => (z * (amplitude p : ℂ)) * (f t : ℂ) := by
    funext t
    simp only [heatTerm, f, Complex.ofReal_mul, mul_assoc]
  obtain ⟨hint, hval⟩ := lift_integral hi (z * (amplitude p : ℂ))
  have hs : (4 * (n.factorial : ℂ)) * ((∫ t : ℝ in Set.Ioi 0, f t) : ℂ) =
      (Real.exp (-(radius p / 2)) : ℂ) * (node p : ℂ) ^ n := by
    rw [integral_complex_ofReal]
    have h := congrArg Complex.ofReal (shell_readout n (radius_nonneg p))
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, node, f] using h
  unfold readout
  rw [he]
  refine ⟨hint, ?_⟩
  rw [hval, mul_left_comm (4 * (n.factorial : ℂ)) (z * (amplitude p : ℂ)),
    hs, momentTerm, ← amplitude_decay p, Complex.ofReal_mul]
  simp only [mul_assoc]

theorem readout_moment (p : Fin d → Nat.Primes) (c : Fin d → ℂ) (n : ℕ) :
    IntegrableOn (fun t => primeHeat p c t * (testProfile n t : ℂ)) (Set.Ioi 0) ∧
      readout (primeHeat p c) n = primeMoment p c n := by
  let F : Fin d → ℝ → ℂ := fun i t => heatTerm (p i) (c i) t * (testProfile n t : ℂ)
  have hi : ∀ i ∈ Finset.univ, Integrable (F i) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun i _ => (readout_term (p i) (c i) n).1
  have he : (fun t => primeHeat p c t * (testProfile n t : ℂ)) = fun t => ∑ i, F i t := by
    funext t
    simp only [primeHeat, Finset.sum_mul, F]
  constructor
  · rw [he]
    exact integrable_finsetSum Finset.univ hi
  · unfold readout
    rw [he, integral_finsetSum Finset.univ hi, Finset.mul_sum, primeMoment_expand]
    exact Finset.sum_congr rfl fun i _ => (readout_term (p i) (c i) n).2

end PrimeRadialHeatIsometry

end
