import MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound
import MethbokeAddon.WeakFouriermanB.PhysicalFourier
import SingularClosure.CriticalSpacesCutoff

/-!
# Canonical half-enstrophy and physical dissipation on the unit three-torus

The index n stands for the physical cutoff n+1. The comparison only
needs a bounded projected error on shorter classical slabs.
-/

set_option autoImplicit false

open Set Filter SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped BigOperators Topology

namespace AttackOnStokes.XRegular
noncomputable section

/-- Gradient-square sum, twice the historical half-enstrophy. -/
def canonicalD (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) (t : ℝ) : ℝ :=
  coefficientDissipation (n + 1) ((canonicalFamily ν hν a n).coeff t)

theorem canonicalD_nonneg (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) (t : ℝ) : 0 ≤ canonicalD ν hν a n t :=
  coefficientDissipation_nonneg _ _

theorem canonicalD_continuousOn (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) : ContinuousOn (canonicalD ν hν a n) (Ici (0 : ℝ)) := by
  unfold canonicalD coefficientDissipation
  apply continuousOn_finset_sum
  intro k hk
  apply continuousOn_finset_sum
  intro i hi
  exact continuousOn_const.mul
    (Complex.continuous_normSq.comp_continuousOn
      ((canonicalFamily ν hν a n).coefficient_continuous k i))

theorem eventual_canonicalD_upper
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      canonicalD ν hν a n t ≤ C := by
  obtain ⟨C, hC⟩ := initial_front_eventual_canonical_enstrophy_bound ν hν a S T u p H hTS
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC] with n hn
  intro t ht
  have h := hn t ht
  change canonicalD ν hν a n t / 2 ≤ C at h
  linarith only [h]

/-- Export the intermediate unit-error estimate from the proof of
EP04 in MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound. -/
theorem eventual_unit_error
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν a u n t) ≤ 1 := by
  obtain ⟨C, A, hC, hA, hdiff⟩ :=
    initial_front_canonical_error_differential_inequality ν hν a S T u p H hTS
  let D : ℕ → ℝ → ℝ := fun n t =>
    coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν a u n t)
  have herror : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) T, D n t ≤ 1 := by
    apply eventually_guarded_cubic_unit_bound_interior
      (D := D) (d := fun n t => deriv (D n) t)
      (epsilon := fun n => A / (((n + 1 : ℕ) : ℝ) ^ 2)) hC.le
    · exact Filter.Eventually.of_forall (fun n => by positivity)
    · exact forcing_div_nat_succ_sq_tendsto_zero A
    · intro n
      exact canonical_error_dissipation_continuousOn_Icc ν hν a S T u p H hTS n
    · intro n
      exact (canonical_error_initial_dissipation ν hν a u H.initial n).le
    · intro n t ht
      obtain ⟨rate, hrate, hbound⟩ := hdiff n t ht
      exact hrate.differentiableAt.hasDerivAt
    · intro n t ht hunit
      obtain ⟨rate, hrate, hbound⟩ := hdiff n t ht
      have hderiv : deriv (D n) t = rate := hrate.deriv
      change deriv (D n) t ≤ _
      rw [hderiv]
      exact hbound
  exact herror

private theorem coefficientDissipation_sub_swap
    (N : ℕ) (c v : FourierCoeff) :
    coefficientDissipation N (v - c) = coefficientDissipation N (c - v) := by
  unfold coefficientDissipation
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.sub_apply, Complex.normSq_eq_norm_sq]
  rw [norm_sub_rev (v k i) (c k i)]

/-- The Sobolev exhaustion includes the origin. Its enstrophy term is zero. -/
private theorem projected_dissipation_sum (N : ℕ) (c : FourierCoeff) :
    coefficientDissipation N c =
      (4 * Real.pi ^ 2) * ∑ ki ∈ sobolevCutoffIndices N, FourierEnstrophyTerm c ki := by
  classical
  have hz : (0 : Frequency) ∉ cutoffModes N := by
    intro h
    exact ((mem_cutoffModes_iff N 0).mp h).2.1 rfl
  unfold sobolevCutoffIndices sobolevCutoffModes
  erw [Finset.sum_product (insert 0 (cutoffModes N)) (Finset.univ : Finset (Fin 3))
    (FourierEnstrophyTerm c), Finset.sum_insert hz]
  simp only [fourierEnstrophyTerm_zero_frequency, Finset.sum_const_zero, zero_add]
  unfold coefficientDissipation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ) * Complex.normSq (c k i) =
    (4 * Real.pi ^ 2) * ((galerkinFreqSq k : ℝ) * Complex.normSq (c k i))
  ring

theorem projected_dissipation_tendsto (v : Field) (hv : SmoothSigmaZero v) :
    Tendsto (fun N : ℕ => coefficientDissipation N (datumFourierCoeff v))
      atTop (𝓝 (physicalDissipation v)) := by
  have hs : Tendsto (fun I : Finset FourierIndex =>
      ∑ ki ∈ I, FourierEnstrophyTerm (datumFourierCoeff v) ki)
      atTop (𝓝 (FourierEnstrophy (datumFourierCoeff v))) :=
    (smoothSigmaZero_fourierEnstrophy_summable v hv).hasSum
  have hsum := hs.comp sobolevCutoffIndices_tendsto_atTop
  rw [smoothSigmaZero_dissipation_eq_fourierEnstrophy v hv]
  simp only [projected_dissipation_sum]
  exact tendsto_const_nhds.mul hsum

/-- At each regular time the full physical gradient square is controlled
eventually by the canonical one. The cutoff threshold may depend on time. -/
theorem eventual_exactD_lower
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) S) :
    ∀ᶠ n in atTop, physicalDissipation (u t) ≤ 2 * canonicalD ν hν a n t + 3 := by
  have hsm := initial_front_smooth_slices ν S a.val u p H t ht
  have hlim := projected_dissipation_tendsto (u t) hsm
  have hband : ∀ᶠ N : ℕ in atTop,
      physicalDissipation (u t) - 1 < coefficientDissipation N (datumFourierCoeff (u t)) :=
    (tendsto_order.mp hlim).1 _ (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hband
  have he := eventual_unit_error ν hν a S t u p H ht.2
  filter_upwards [eventually_ge_atTop N₀, he] with n hn herr
  have hproj := hN₀ (n + 1) (by omega)
  have hunit := herr t ⟨ht.1, le_rfl⟩
  have hcmp := coefficientDissipation_le_error_plus_reference (n + 1)
    (cutoffCoeff (n + 1) (datumFourierCoeff (u t))) ((canonicalFamily ν hν a n).coeff t)
  rw [coefficientDissipation_cutoff_eq, coefficientDissipation_sub_swap] at hcmp
  change coefficientDissipation (n + 1) (datumFourierCoeff (u t)) ≤
    2 * coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν a u n t) +
      2 * canonicalD ν hν a n t at hcmp
  linarith only [hproj, hunit, hcmp]

end
end AttackOnStokes.XRegular
