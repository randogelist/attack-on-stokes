import PriorityBase.SolenoidalCutoff
import ModifiedNSE.PhysicalPressure

/-! A bounded skew potential for every smooth mean-zero solenoidal torus datum. -/
namespace PriorityBase.LocalizationPotential
open ModifiedNSE PhysicalFourierSynthesis MeasureTheory SolenoidalCutoff
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}

private def angularUnit : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem angular_ne : angularUnit ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

/-- Antisymmetric inverse-divergence multiplier, with its zero mode set by
the convention for division by zero. -/
def coeff (c : Coeff d) (i j : Fin d) (k : Mode d) : ℂ :=
  angularUnit⁻¹ * (((k j : ℂ) / (latticeSq k : ℂ)) * c k i -
    ((k i : ℂ) / (latticeSq k : ℂ)) * c k j)

private theorem moments (a : Physical.Field d) (ha : Periodic.Admissible a)
    (i j : Fin d) (m : ℕ) :
    Summable fun k => LatticeMoments.wienerWeight m k * ‖coeff (Physical.coeff a) i j k‖ := by
  let c := Physical.coeff a
  have bound (k : Mode d) : ‖coeff c i j k‖ ≤ ‖angularUnit⁻¹‖ * (‖c k i‖ + ‖c k j‖) := by
    rw [coeff, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right (PhysicalPressure.ratio_bound k j) (norm_nonneg (c k i)))
      (by simpa using mul_le_mul_of_nonneg_right (PhysicalPressure.ratio_bound k i) (norm_nonneg (c k j)))
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (LatticeMoments.weight_nonneg _ _) (norm_nonneg _)) _
    (((LatticeMoments.physical_moment_summable a ha m i).add
      (LatticeMoments.physical_moment_summable a ha m j)).mul_left ‖angularUnit⁻¹‖)
  intro k
  calc
    _ ≤ LatticeMoments.wienerWeight m k * (‖angularUnit⁻¹‖ * (‖c k i‖ + ‖c k j‖)) :=
      mul_le_mul_of_nonneg_left (bound k) (LatticeMoments.weight_nonneg _ _)
    _ = _ := by dsimp [c]; ring

private theorem physical_zero (a : Physical.Field d) (ha : Periodic.Admissible a) (i : Fin d) :
    Physical.coeff a 0 i = 0 := by
  have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have hvol : (volume : Measure (Periodic.Torus d)) = Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle) := by
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
    rw [hc]
  let L : Periodic.Space d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  have h : (∫ x, L (a x)) = 0 := by
    rw [L.integral_comp_comm ((InitialEnergy.continuous_of_admissible ha).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), ha.2.2, map_zero]
  unfold Physical.coeff UnitAddTorus.mFourierCoeff
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
  change (∫ x, (a x i : ℂ) ∂Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)) = 0
  rw [← hvol, integral_complex_ofReal]
  exact_mod_cast h

private theorem contraction (a : Physical.Field d) (ha : Periodic.Admissible a)
    (i : Fin d) (k : Mode d) :
    ∑ j : Fin d, derivativeSymbol j k * coeff (Physical.coeff a) i j k = Physical.coeff a k i := by
  by_cases hk : k = 0
  · subst k
    simp [derivativeSymbol, physical_zero a ha i]
  have hsq : latticeSq k ≠ 0 := by
    intro hz
    apply hk
    funext j
    have le : k j ^ 2 ≤ latticeSq k :=
      Finset.single_le_sum (fun l _ => sq_nonneg (k l)) (Finset.mem_univ j)
    rw [hz] at le
    change k j = 0
    nlinarith [sq_nonneg (k j)]
  have hn : (latticeSq k : ℂ) ≠ 0 := by exact_mod_cast hsq
  have normsq : ∑ j : Fin d, (k j : ℂ)^2 = (latticeSq k : ℂ) := by
    simp [latticeSq]
  let c := Physical.coeff a
  have term (j : Fin d) : derivativeSymbol j k * coeff c i j k =
      (((k j : ℂ)^2) * c k i - (k i : ℂ) * ((k j : ℂ) * c k j)) / (latticeSq k : ℂ) := by
    change (angularUnit * (k j : ℂ)) * _ = _
    unfold coeff
    field_simp [angular_ne, hn]
  change (∑ j, derivativeSymbol j k * coeff c i j k) = c k i
  simp_rw [term]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    DimensionInitial.physical_coeff_solenoidal a ha, normsq]
  field_simp
  simp

/-- The potential is synthesized on the Euclidean lift of the same unit torus. -/
def potential (a : Physical.Field d) : Potential d := fun i j x =>
  (scalar (coeff (Physical.coeff a) i j) (Periodic.quotientPoint x)).re

theorem smooth_potential (a : Physical.Field d) (ha : Periodic.Admissible a) (i j : Fin d) :
    ContDiff ℝ ∞ (potential a i j) :=
  Complex.reCLM.contDiff.comp (scalar_contDiff _ (moments a ha i j))

theorem skew_potential (a : Physical.Field d) (i j : Fin d) :
    potential a i j = -potential a j i := by
  funext x
  change (∑' k, UnitAddTorus.mFourier k _ * coeff _ i j k).re =
    -(∑' k, UnitAddTorus.mFourier k _ * coeff _ j i k).re
  rw [← Complex.neg_re, ← tsum_neg]
  congr 1
  apply tsum_congr
  intro k
  unfold coeff
  ring

private theorem char_norm (k : Mode d) (y : Periodic.Torus d) :
    ‖UnitAddTorus.mFourier k y‖ ≤ 1 := by
  simpa only [UnitAddTorus.mFourier_norm] using (UnitAddTorus.mFourier k).norm_coe_le_norm y

/-- Uniform entrywise bound, independent of the localization radius. -/
theorem potential_bound (a : Physical.Field d) (ha : Periodic.Admissible a) (i j : Fin d)
    (x : Euclidean.Space d) :
    |potential a i j x| ≤ ∑' k, ‖coeff (Physical.coeff a) i j k‖ := by
  let b := coeff (Physical.coeff a) i j
  have hb : Summable (fun k => ‖b k‖) := by
    simpa [b, LatticeMoments.wienerWeight] using moments a ha i j 0
  apply (Complex.abs_re_le_norm _).trans
  change ‖∑' k, UnitAddTorus.mFourier k (Periodic.quotientPoint x) * b k‖ ≤ ∑' k, ‖b k‖
  apply tsum_of_norm_bounded hb.hasSum
  intro k
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (char_norm k (Periodic.quotientPoint x)) (norm_nonneg (b k))

/-- Taking the row divergence recovers the original velocity at every point
before any localization. The derivatives and datum are the native operators. -/
theorem flux_potential (a : Physical.Field d) (ha : Periodic.Admissible a) :
    flux (potential a) = fun x => a (Periodic.quotientPoint x) := by
  funext x
  ext i
  let b (j : Fin d) := coeff (Physical.coeff a) i j
  let y := Periodic.quotientPoint x
  let f (j : Fin d) (k : Mode d) := UnitAddTorus.mFourier k y * (derivativeSymbol j k * b j k)
  have summable (j : Fin d) : Summable (f j) := by
    have hs : Summable (fun k => ‖derivativeSymbol j k * b j k‖) := by
      simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
        derivative_moments (b j) (moments a ha i j) j 0
    exact Summable.of_norm_bounded hs (fun k => by
      dsimp only [f]; rw [norm_mul]; simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (char_norm k y) (norm_nonneg _))
  have entry (j : Fin d) : fderiv ℝ (potential a i j) x (Euclidean.basis j) = (∑' k, f j k).re := by
    let G := fun z : Euclidean.Space d => scalar (b j) (Periodic.quotientPoint z)
    have hG := ((scalar_contDiff (b j) (moments a ha i j)).differentiable (by simp) x).hasFDerivAt
    have hr := Complex.reCLM.hasFDerivAt.comp x hG
    change fderiv ℝ (Complex.reCLM ∘ G) x (Euclidean.basis j) = _
    rw [hr.fderiv]
    change (fderiv ℝ G x (Euclidean.basis j)).re = _
    exact congrArg Complex.re (scalar_lift_fderiv_single (b j) (moments a ha i j) x j)
  change (∑ j, fderiv ℝ (potential a i j) x (Euclidean.basis j)) = a y i
  simp_rw [entry]
  rw [← Complex.re_sum, ← Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => summable j)]
  have he (k : Mode d) : (∑ j, f j k) = UnitAddTorus.mFourier k y * Physical.coeff a k i := by
    dsimp only [f, b]
    rw [← Finset.mul_sum, contraction a ha i k]
  simp_rw [he]
  exact congrArg Complex.re (scalar_coeff a ha i y)

private def profile (d : ℕ) : ContDiffBump (0 : Euclidean.Space d) :=
  ⟨3, 4, by norm_num, by norm_num⟩

/-- Smooth compactly supported Euclidean data obtained from any admissible
periodic field, using the same profile at all positive radii. -/
def localized (a : Physical.Field d) (ha : Periodic.Admissible a) (R : ℝ) (hR : 0 < R) :
    Euclidean.Datum d :=
  datum (scaledBump (profile d) R hR) (potential a) (smooth_potential a ha) (skew_potential a)

theorem localized_eq (a : Physical.Field d) (ha : Periodic.Admissible a) {R : ℝ} (hR : 0 < R)
    {x : Euclidean.Space d} (hx : x ∈ Metric.closedBall 0 (2 * R)) :
    (localized a ha R hR).value x = a (Periodic.quotientPoint x) := by
  apply (datum_eq_on_ball _ _ (smooth_potential a ha) (skew_potential a) ?_).trans
    (congrFun (flux_potential a ha) x)
  apply Metric.mem_ball.mpr
  change dist x 0 < R * 3
  linarith [Metric.mem_closedBall.mp hx]

theorem localized_zero (a : Physical.Field d) (ha : Periodic.Admissible a) {R : ℝ} (hR : 0 < R)
    {x : Euclidean.Space d} (hx : x ∉ Metric.closedBall 0 (4 * R)) :
    (localized a ha R hR).value x = 0 := by
  apply datum_zero_off _ _ (smooth_potential a ha) (skew_potential a)
  change x ∉ Metric.closedBall 0 (R * 4)
  simpa [mul_comm] using hx

private def entryBound (a : Physical.Field d) (i j : Fin d) :=
  ∑' k, ‖coeff (Physical.coeff a) i j k‖

/-- One bound for the torus field and every Euclidean localization at radius
R ≥ 1. Its value depends only on the datum and the dimension. -/
theorem uniform_localization_bound (a : Physical.Field d) (ha : Periodic.Admissible a) :
    ∃ B ≥ (0 : ℝ), (∀ x, ‖a x‖ ≤ B) ∧ ∀ R (hR : 1 ≤ R) x,
      ‖(localized a ha R (zero_lt_one.trans_le hR)).value x‖ ≤ B := by
  let M := ∑ i : Fin d, ∑ j : Fin d, entryBound a i j
  have ep (i j : Fin d) : 0 ≤ entryBound a i j := tsum_nonneg fun _ => norm_nonneg _
  have Mp : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ep i j
  have cap (i j : Fin d) (x : Euclidean.Space d) : |potential a i j x| ≤ M := by
    apply (potential_bound a ha i j x).trans
    exact (Finset.single_le_sum (fun l _ => ep i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => ep i j) (Finset.mem_univ i))
  obtain ⟨U, hU⟩ := isCompact_univ.exists_bound_of_continuousOn
    (InitialEnergy.continuous_of_admissible ha).continuousOn
  have hp : 0 ≤ U := (norm_nonneg (a 0)).trans (hU 0 (Set.mem_univ _))
  have lift (x : Euclidean.Space d) : ‖flux (potential a) x‖ ≤ U := by
    rw [flux_potential a ha]
    exact hU _ (Set.mem_univ _)
  obtain ⟨L, hL, bound⟩ := scaled_datum_bound (profile d) (smooth_potential a ha) (skew_potential a) cap lift
  have nonneg : 0 ≤ (d : ℝ)^2 * M := mul_nonneg (sq_nonneg _) Mp
  refine ⟨U + (d : ℝ)^2 * M * L, add_nonneg hp (mul_nonneg nonneg hL),
    fun x => (hU x (Set.mem_univ _)).trans (le_add_of_nonneg_right (mul_nonneg nonneg hL)), ?_⟩
  intro R hR x
  apply (bound R (zero_lt_one.trans_le hR) x).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ nonneg
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) hL).trans_eq (one_mul _)

end
end PriorityBase.LocalizationPotential
