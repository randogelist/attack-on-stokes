import XRegular
import SingularClosure.InitialCutoffBounds
import SingularClosure.GalerkinEnergyIntegral
import SingularClosure.PeriodicSobolev

/-! Initial Bessel control and a cutoff-dependent contraction time.
The time is uniform in the datum. The energy identity and a spectral
bound suffice, without differentiating the finite-dimensional flow. -/

set_option autoImplicit false

open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped Interval

namespace T3Liouville

theorem initial_ball (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      coefficientDissipation (n + 1) ((canonicalFamily ν hν a n).coeff 0) ≤ R ^ 2 := by
  have hi : ∀ n : ℕ, coefficientDissipation (n + 1)
      ((canonicalFamily ν hν a n).coeff 0) ≤ physicalDissipation a.val :=
    fun n => (canonicalFamily ν hν a n).coefficientDissipation_initial_le a.property
  have hD : 0 ≤ physicalDissipation a.val :=
    (coefficientDissipation_nonneg 1 ((canonicalFamily ν hν a 0).coeff 0)).trans (hi 0)
  refine ⟨physicalDissipation a.val + 1, by positivity, ?_⟩
  intro n
  exact (hi n).trans (by nlinarith only [hD, sq_nonneg (physicalDissipation a.val)])

theorem dissipation_le_cutoff_energy (N : ℕ) (c : FourierCoeff) :
    coefficientDissipation N c ≤
      (2 * Real.pi) ^ 2 * (N : ℝ) ^ 2 * coefficientEnergy N c := by
  unfold coefficientDissipation coefficientEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hZ : galerkinFreqSq k ≤ (N : ℤ) ^ 2 := ((mem_cutoffModes_iff N k).mp hk).2.2
  have hR : (galerkinFreqSq k : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hZ
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Complex.normSq_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (sq_nonneg _)) (sq_nonneg _)

theorem energy_time_bound {ν : ℝ} (hν : 0 < ν) {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) {T : ℝ} (hT : 0 ≤ T) :
    2 * ν * T * coefficientEnergy N (g.coeff T) ≤ coefficientEnergy N (g.coeff 0) := by
  have hint : (∫ _t in (0 : ℝ)..T, coefficientEnergy N (g.coeff T)) ≤
      ∫ t in (0 : ℝ)..T, coefficientDissipation N (g.coeff t) := by
    apply intervalIntegral.integral_mono_on hT intervalIntegrable_const
      (g.coefficientDissipation_intervalIntegrable hT)
    intro t ht
    exact (g.coefficientEnergy_antitoneOn hν.le (mem_Ici.mpr ht.1) (mem_Ici.mpr hT) ht.2).trans
      (coefficientEnergy_le_dissipation N (g.coeff t))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  calc
    2 * ν * T * coefficientEnergy N (g.coeff T)
        = 2 * ν * (T * coefficientEnergy N (g.coeff T)) := mul_assoc _ _ _
    _ ≤ 2 * ν * (∫ t in (0 : ℝ)..T, coefficientDissipation N (g.coeff t)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ coefficientEnergy N (g.coeff 0) := by
      rw [← g.coefficientEnergy_integral_identity hT]
      exact le_add_of_nonneg_left (coefficientEnergy_nonneg _ _)

theorem contraction_after {ν : ℝ} (hν : 0 < ν) {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) {T : ℝ} (hT : 0 ≤ T)
    (hcut : (2 * Real.pi) ^ 2 * (N : ℝ) ^ 2 ≤ 2 * ν * T) :
    coefficientDissipation N (g.coeff T) ≤ coefficientDissipation N (g.coeff 0) := by
  calc
    coefficientDissipation N (g.coeff T)
        ≤ (2 * Real.pi) ^ 2 * (N : ℝ) ^ 2 * coefficientEnergy N (g.coeff T) :=
      dissipation_le_cutoff_energy N (g.coeff T)
    _ ≤ 2 * ν * T * coefficientEnergy N (g.coeff T) :=
      mul_le_mul_of_nonneg_right hcut (coefficientEnergy_nonneg _ _)
    _ ≤ coefficientEnergy N (g.coeff 0) := energy_time_bound hν g hT
    _ ≤ coefficientDissipation N (g.coeff 0) := coefficientEnergy_le_dissipation _ _

theorem eventual_contraction (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ b : SmoothDatum,
      canonicalD ν hν b n T ≤ canonicalD ν hν b n 0 := by
  let M : ℝ := (2 * Real.pi) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (M / (2 * ν))]
    with T hT hM
  have hcut : M ≤ 2 * ν * T := by
    rw [mul_comm (2 * ν)]
    exact (div_le_iff₀ (by positivity : 0 < 2 * ν)).mp hM
  intro b
  exact contraction_after hν (canonicalFamily ν hν b n) hT hcut

end T3Liouville
