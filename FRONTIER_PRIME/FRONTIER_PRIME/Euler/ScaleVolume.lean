import FRONTIER_PRIME.Euler.MixedScaling

/-! The archimedean change of variables has one real dimension per real
place and two per complex place. The measure multiplier is the reciprocal
of the positive real determinant. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped Classical
set_option autoImplicit false
noncomputable section

private def scaleBlocks {ι E : Type} [AddCommGroup E] [Module ℝ E] (a : ι → ℝ) :
    (ι → E) →ₗ[ℝ] (ι → E) :=
  LinearMap.pi (fun i => (a i • (LinearMap.id : E →ₗ[ℝ] E)).comp (LinearMap.proj i))

private theorem det_scaleBlocks {ι E : Type} [Fintype ι] [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (a : ι → ℝ) :
    LinearMap.det (scaleBlocks (E := E) a) = ∏ i, a i ^ Module.finrank ℝ E := by
  rw [scaleBlocks, LinearMap.det_pi (fun i => a i • (LinearMap.id : E →ₗ[ℝ] E))]
  simp only [LinearMap.det_smul, LinearMap.det_id, mul_one]

private theorem scale_exp_product {ι : Type} [Fintype ι]
    (f : Fin (Fintype.card ι) → ℝ) (a : ℝ) :
    (∏ i : ι, Real.exp (f (Fintype.equivFin ι i) - a)) =
      Real.exp ((∑ j, f j) - (Fintype.card ι : ℝ) * a) := by
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Equiv.sum_comp (Fintype.equivFin ι) f,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

variable (K : Type) [Field K] [NumberField K]

theorem scaleLinear_det_blocks (u : PlaceVector K) (c : ℝ) :
    LinearMap.det (scaleLinear K u c) =
      (∏ w, realScale K u c w) * ∏ w, complexScale K u c w ^ 2 := by
  change LinearMap.det ((scaleBlocks (E := ℝ) (realScale K u c)).prodMap
    (scaleBlocks (E := ℂ) (complexScale K u c))) = _
  rw [LinearMap.det_prodMap, det_scaleBlocks, det_scaleBlocks,
    CommSemiring.finrank_self, Complex.finrank_real_complex]
  simp only [pow_one]

theorem scale_product (u : PlaceVector K) {c : ℝ} (hu : placeWeight u = 0) (hc : 0 < c) :
    (∏ w, realScale K u c w) * (∏ w, complexScale K u c w ^ 2) =
      (2 : ℝ) ^ nrComplexPlaces K / c := by
  let a := Real.log c / (Module.finrank ℚ K : ℝ)
  have hr : (∏ w, realScale K u c w) =
      Real.exp ((∑ j, u.1 j) - (nrRealPlaces K : ℝ) * a) :=
    scale_exp_product (ι := RealPlaceIndex K) u.1 a
  have hz : (∏ w, complexScale K u c w ^ 2) =
      (2 : ℝ) ^ nrComplexPlaces K * Real.exp ((∑ j, u.2 j) - (nrComplexPlaces K : ℝ) * a) ^ 2 := by
    simp only [complexScale, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow]
    rw [scale_exp_product (ι := ComplexPlaceIndex K) u.2 a] <;> rfl
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Module.finrank ℚ K from Module.finrank_pos).ne'
  have hdim : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) =
      (Module.finrank ℚ K : ℝ) := by exact_mod_cast card_add_two_mul_card_eq_rank K
  have ha : ((nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ)) * a = Real.log c := by
    unfold a
    rw [hdim, mul_comm, div_mul_cancel₀ _ hd]
  have he : ((∑ j, u.1 j) - (nrRealPlaces K : ℝ) * a) +
      (((∑ j, u.2 j) - (nrComplexPlaces K : ℝ) * a) +
       ((∑ j, u.2 j) - (nrComplexPlaces K : ℝ) * a)) = -Real.log c := by
    unfold placeWeight at hu
    linarith only [hu, ha]
  rw [hr, hz, mul_left_comm, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, he,
    Real.exp_neg, Real.exp_log hc, div_eq_mul_inv]

theorem scaleLinear_det (u : PlaceVector K) {c : ℝ} (hu : placeWeight u = 0) (hc : 0 < c) :
    LinearMap.det (scaleLinear K u c) = (2 : ℝ) ^ nrComplexPlaces K / c :=
  (scaleLinear_det_blocks K u c).trans (scale_product K u hu hc)

theorem scaleMixed_volume (u : PlaceVector K) {c : ℝ} (hu : placeWeight u = 0) (hc : 0 < c) :
    Measure.map (scaleMixed K u c) volume =
      ENNReal.ofReal (c / (2 : ℝ) ^ nrComplexPlaces K) • (volume : Measure (mixedSpace K)) := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change Measure.map (scaleLinear K u c) volume = _
  have hn : LinearMap.det (scaleLinear K u c) ≠ 0 := by
    rw [scaleLinear_det K u hu hc]
    positivity
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,
    scaleLinear_det K u hu hc, inv_div, abs_of_pos (by positivity)]

end
end FrontierPrime.Expanded.IdealOrbit
