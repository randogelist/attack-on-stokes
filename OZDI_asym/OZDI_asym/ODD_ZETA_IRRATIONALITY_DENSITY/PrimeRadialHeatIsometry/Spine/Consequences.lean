import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.LaguerreReadout
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.FiniteRecovery
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.PrimeGram

/-! # Exact reconstruction and the finite lower bound on total energy. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

open MeasureTheory

variable {d : ℕ} {p : Fin d → Nat.Primes} {c : Fin d → ℂ}

/-- First recover the finite moments. The basis coefficients use only the support. -/
theorem recover_prime (hp : Function.Injective p) (c : Fin d → ℂ) (i : Fin d) :
    c i = 1 / (weight (p i) : ℂ) * ∑ n : Fin d,
      lagrangeCoeff (node ∘ p) i n * primeMoment p c n.val :=
  recover (w := weight ∘ p) (fun j => weight_pos (p j)) (node_injective.comp hp) c i

theorem recover_heat (hp : Function.Injective p) (c : Fin d → ℂ) (i : Fin d) :
    c i = 1 / (weight (p i) : ℂ) * ∑ n : Fin d,
      lagrangeCoeff (node ∘ p) i n * readout (primeHeat p c) n.val := by
  have hr : readout (primeHeat p c) = primeMoment p c :=
    funext fun n => (readout_moment p c n).2
  rw [hr]
  exact recover_prime hp c i

/-- Two signals agreeing almost everywhere have the same finite readouts. -/
theorem heat_injective_ae (hp : Function.Injective p) {h : Fin d → ℂ}
    (he : primeHeat p c =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] primeHeat p h) :
    c = h := by
  have hr (k : ℕ) : readout (primeHeat p c) k = readout (primeHeat p h) k := by
    unfold readout
    apply congrArg ((4 * (k.factorial : ℂ)) * ·)
    apply integral_congr_ae
    filter_upwards [he] with t ht
    exact congrArg (· * (testProfile k t : ℂ)) ht
  apply moment_injective (w := weight ∘ p) (fun i => weight_pos (p i))
    (node_injective.comp hp)
  funext n
  change primeMoment p c n.val = primeMoment p h n.val
  exact (readout_moment p c n.val).2.symm.trans
    ((hr n.val).trans (readout_moment p h n.val).2)

theorem finite_energy_bound (p : Fin d → Nat.Primes) (c : Fin d → ℂ) :
    (∑ n : Fin d, ‖primeMoment p c n.val‖ ^ 2 / denom n.val) ≤
      4 * ∫ t : ℝ in Set.Ioi 0, ‖primeHeat p c t‖ ^ 2 / t := by
  rw [Fin.sum_univ_eq_sum_range (fun n => ‖primeMoment p c n‖ ^ 2 / denom n)]
  exact sum_le_hasSum (Finset.range d) (fun n _ => div_nonneg (sq_nonneg _) (denom_pos n).le)
    (heat_energy p c).2

theorem heat_energy_pos (hp : Function.Injective p) (hc : c ≠ 0) :
    0 < 4 * ∫ t : ℝ in Set.Ioi 0, ‖primeHeat p c t‖ ^ 2 / t := by
  refine lt_of_lt_of_le ?_ (finite_energy_bound p c)
  exact finite_energy_pos (w := weight ∘ p) (fun i => weight_pos (p i))
    (node_injective.comp hp) hc

/-- Diagonal isometry, in derivatives of the finite Dirichlet polynomial. -/
theorem derivative_energy (p : Fin d → Nat.Primes) (c : Fin d → ℂ) :
    HasSum (fun n => (5 / 2 : ℝ) ^ (2 * n) *
        ‖iteratedDeriv n (primeDirichlet p c) 3‖ ^ 2 / denom n)
      (4 * ∫ t : ℝ in Set.Ioi 0, ‖primeHeat p c t‖ ^ 2 / t) := by
  have hscale : ‖(5 / 2 : ℂ)‖ = (5 / 2 : ℝ) := by
    rw [norm_div, Complex.norm_ofNat 5, Complex.norm_ofNat 2]
  refine (heat_energy p c).2.congr_fun fun n => ?_
  rw [moment_deriv, norm_mul, norm_pow, hscale, mul_pow, ← pow_mul, Nat.mul_comm n 2]

end PrimeRadialHeatIsometry

end
