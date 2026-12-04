import Spine.Bridges.O6NativeBalanceLimit
import Spine.Bridges.HomogeneousDiagonal
import Spine.Bridges.QFAAdmissionGradient
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# O6: physical Fourier midpoint and reverse signed-excess estimate

The midpoint inequalities refer to the literal Fourier charges in
DimensionalGGHMMSM, and retain infinity. In the Euclidean planar case,
reuse the actual weak-gradient calibration candidate of O1 rather than
request a second physical gradient. The periodic weak-gradient
identification is still a separate input.

The reverse estimate shows the limitation of the logarithmic reformulation:
under the critical product pairing estimate, finite action controls
signed excess. The forward estimate is in O6NativeBalanceLimit.
No cutoff-uniform probability bound is inferred from this equivalence.
Native compilation of this file and its imported candidates is pending.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.O6PhysicalMidpoint

open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O6PrefixExhaustion O6NativeBalanceLimit

noncomputable section

section Fourier

variable {α : Type*} [MeasurableSpace α]

/-- Relate the literal squared physical Fourier weight to the previously
proved homogeneous interpolation theorem. -/
theorem moment_eq_energy (μ : Measure α) (ρ amp : α → ℝ)
    (hr : ∀ x, 0 ≤ ρ x) (ha : ∀ x, 0 ≤ amp x) (m : ℕ) :
    (∫⁻ x, ENNReal.ofReal (ρ x ^ m * (amp x)^2) ∂μ) =
      SobolevProduct.energy μ ρ m (fun x => ENNReal.ofReal (amp x)) := by
  unfold SobolevProduct.energy
  apply lintegral_congr
  intro x
  rw [SobolevProduct.factor, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (ha x)),
    mul_pow, Real.sq_sqrt (pow_nonneg (hr x) _)]

theorem wholeSq_midpoint (d q : ℕ) (u : Field (euclidean d)) :
    (wholeSq d (q+1) u)^2 ≤ wholeSq d q u * wholeSq d (q+2) u := by
  let ρ : Vec d → ℝ := fun ξ => 2 * Real.pi * ‖ξ‖
  let amp : Vec d → ℝ := fun ξ => ‖wholeFourier d u ξ‖
  have hr : ∀ ξ, 0 ≤ ρ ξ := fun _ => by dsimp [ρ]; positivity
  have ha : ∀ ξ, 0 ≤ amp ξ := fun _ => norm_nonneg _
  have hm : Measurable ρ := measurable_const.mul measurable_norm
  have hma : Measurable amp := (wholeFourier d u).stronglyMeasurable.measurable.norm
  have eq (m : ℕ) : wholeSq d m u =
      SobolevProduct.energy volume ρ m (fun ξ => ENNReal.ofReal (amp ξ)) :=
    moment_eq_energy volume ρ amp hr ha m
  rw [eq, eq, eq]
  exact HomogeneousDiagonal.interpolation volume ρ hm hr q _
    (ENNReal.measurable_ofReal.comp hma)

/-- Mean-zero lattice version, with the zero Fourier coefficient removed
at every order including order zero. -/
theorem torusSq_midpoint (d q : ℕ) (u : Field (periodic d)) :
    (torusSq d (q+1) u)^2 ≤ torusSq d q u * torusSq d (q+2) u := by
  let ρ : (Fin d → ℤ) → ℝ := fun k => 2 * Real.pi * ‖latticeVector d k‖
  let amp : (Fin d → ℤ) → ℝ := fun k =>
    if k = 0 then 0 else ‖torusFourier d u k‖
  have hr : ∀ k, 0 ≤ ρ k := fun _ => by dsimp [ρ]; positivity
  have ha : ∀ k, 0 ≤ amp k := by
    intro k
    dsimp [amp]
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have eq (m : ℕ) : torusSq d m u =
      SobolevProduct.energy Measure.count ρ m (fun k => ENNReal.ofReal (amp k)) := by
    rw [← moment_eq_energy Measure.count ρ amp hr ha m, lintegral_count]
    unfold torusSq
    apply tsum_congr
    intro k
    by_cases hk : k = 0 <;> simp [hk, amp, ρ]
  rw [eq, eq, eq]
  exact HomogeneousDiagonal.interpolation Measure.count ρ (measurable_of_countable ρ)
    hr q _ (measurable_of_countable _)

end Fourier

/-- On the original Euclidean weak path, the midpoint inequality is
calibrated by O1's literal physical L² and gradient identities. -/
theorem whole_planar_calibration (ν : ℝ) (a : Field (euclidean 2))
    (p : LHPath (euclidean 2) ν a) (H : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      (wholeSq 2 1 (p.1 t))^2 ≤
        ENNReal.ofReal (‖p.1 t‖^2 * dissip (euclidean 2) p.2.grad t) := by
  have hsub : Icc (0 : ℝ) H ⊆ Ici 0 := fun _ ht => ht.1
  have hg := (QFAAdmissionGradient.gradientCalibration 2 ν a p).filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hg] with t ht
  calc
    _ ≤ wholeSq 2 0 (p.1 t) * wholeSq 2 2 (p.1 t) :=
      wholeSq_midpoint 2 0 (p.1 t)
    _ ≤ ENNReal.ofReal (‖p.1 t‖^2) *
        ENNReal.ofReal (dissip (euclidean 2) p.2.grad t) := by
      rw [QFAAdmissionGradient.wholeSq_zero]
      exact mul_le_mul_left ht _
    _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm

/-- No statistical assumption or further gradient calibration is required
for the Euclidean planar prefix, once O1's spatial proof is available.
Global weak existence from the given data remains an input. -/
theorem O6_EUCLIDEAN_PLANAR_PREFIX
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (ν : ℝ) (hν : 0 < ν) (datum : S → Field (euclidean 2))
    (existsPath : ∀ a : S, Nonempty (LHPath (euclidean 2) ν (datum a))) :
    ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath (euclidean 2) ν (datum a),
      action (euclidean 2) (wholeSq 2 1) ν p.1 (Icc 0 (horizon n)) < ⊤ := by
  apply Eventually.of_forall
  intro a n
  obtain ⟨p⟩ := existsPath a
  have hn : 0 ≤ horizon n := by unfold horizon; positivity
  exact ⟨p, (energy_only_action_bound (euclidean 2) (wholeSq 2 1) hν p hn
    (whole_planar_calibration ν (datum a) p (horizon n))).trans_lt ENNReal.ofReal_lt_top⟩

section Reverse

/-- Young absorption at the critical pairing, with F the fourth power
of the midpoint norm. No square-root representation of the signed
production is needed. -/
theorem excess_pointwise_le_action
    {ν Y Z P F C : ℝ} (hν : 0 < ν)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hf : 0 ≤ F)
    (pairing : P^2 ≤ C^2 * F * Z) :
    (2*P - ν*Z)/(ν^2 + Y) ≤ C^2 * (F/ν^3) := by
  have hden : 0 < ν^2 + Y := add_pos_of_pos_of_nonneg (pow_pos hν 2) hy
  have habs : 2*P - ν*Z ≤ C^2*F/ν := by
    rcases eq_or_lt_of_le hz with hzero | hpos
    · have hp : P = 0 := by
        rw [← hzero] at pairing
        nlinarith [sq_nonneg P]
      rw [← hzero, hp]
      positivity
    · apply (le_div_iff₀ hν).mpr
      apply le_of_mul_le_mul_right _ hpos
      nlinarith only [pairing, sq_nonneg (ν*Z-P)]
  apply (div_le_iff₀ hden).mpr
  calc
    2*P - ν*Z ≤ C^2*F/ν := habs
    _ = (C^2 * (F/ν^3)) * ν^2 := by field_simp [hν.ne'] <;> ring
    _ ≤ (C^2 * (F/ν^3)) * (ν^2+Y) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) (by positivity)

/-- The signed cumulative excess is bounded by the same normalized
action. This is a converse estimate to the earlier log-action bound,
under the native critical product pairing inequality. -/
theorem signed_excess_le_action {ν H C : ℝ} (hν : 0 < ν)
    (Y Z P F : ℝ → ℝ)
    (hy : ∀ t ∈ Icc 0 H, 0 ≤ Y t)
    (hz : ∀ t ∈ Icc 0 H, 0 ≤ Z t)
    (hf : ∀ t ∈ Icc 0 H, 0 ≤ F t)
    (hY : ContinuousOn Y (Icc 0 H)) (hZ : ContinuousOn Z (Icc 0 H))
    (hP : ContinuousOn P (Icc 0 H)) (hF : ContinuousOn F (Icc 0 H))
    (pairing : ∀ t ∈ Icc 0 H, (P t)^2 ≤ C^2 * F t * Z t)
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    (∫ r in Icc 0 t, excessRate ν Y Z P r) ≤
      C^2 * (∫ r in Icc 0 H, F r / ν^3) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hR := ((excessRate_continuousOn hν Y Z P hy hY hZ hP).mono hsub).integrableOn_compact
    isCompact_Icc
  have hA : IntegrableOn (fun r => F r / ν^3) (Icc 0 H) :=
    (hF.div_const _).integrableOn_compact isCompact_Icc
  have hA' := (hA.mono_set hsub).const_mul (C^2)
  calc
    _ ≤ ∫ r in Icc 0 t, C^2 * (F r / ν^3) := by
      apply integral_mono_ae hR hA'
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hh := hsub hr
      exact excess_pointwise_le_action hν (hy r hh) (hz r hh) (hf r hh) (pairing r hh)
    _ = C^2 * (∫ r in Icc 0 t, F r / ν^3) := by rw [integral_const_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      apply setIntegral_mono_set hA
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact div_nonneg (hf r hr) (pow_nonneg hν.le _)
      · exact ae_of_all _ hsub

end Reverse

#check @wholeSq_midpoint
#check @torusSq_midpoint
#check @O6_EUCLIDEAN_PLANAR_PREFIX
#check @signed_excess_le_action

end
end AttackOnStokes.Bridges.O6PhysicalMidpoint
