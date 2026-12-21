import FRONTIER_PRIME.Euler.ArchLogs

/-! Logarithmic coordinates on the archimedean space. The real coordinate
is the full weighted sum. The remaining coordinates are Dirichlet's
weighted logarithms with the common dilation removed. -/
namespace FrontierPrime.Expanded
open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open scoped Classical
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

private def placeSplitLinear : (InfinitePlace K → ℝ) →ₗ[ℝ] PlaceVector K where
  toFun := placeVector
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem placeSplit_injective : Function.Injective (placeSplitLinear K) := by
  intro f g h
  change placeVector f = placeVector g at h
  funext w
  rcases w.isReal_or_isComplex with hw | hw
  · have hh := congrFun (congrArg Prod.fst h)
      ((Fintype.equivFin {v : InfinitePlace K // IsReal v}) ⟨w, hw⟩)
    simpa only [placeVector, Equiv.symm_apply_apply] using hh
  · have hh := congrFun (congrArg Prod.snd h)
      ((Fintype.equivFin {v : InfinitePlace K // IsComplex v}) ⟨w, hw⟩)
    simpa only [placeVector, Equiv.symm_apply_apply] using hh

private def placeSplit : (InfinitePlace K → ℝ) ≃L[ℝ] PlaceVector K :=
  ((placeSplitLinear K).linearEquivOfInjective (placeSplit_injective K) (by
    simp only [PlaceVector, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
    exact card_eq_nrRealPlaces_add_nrComplexPlaces K)).toContinuousLinearEquiv

private def archTotal : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ w : InfinitePlace K, (mult w : ℝ) * f w
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    change (∑ w : InfinitePlace K, (mult w : ℝ) * (a * f w)) =
      a * ∑ w : InfinitePlace K, (mult w : ℝ) * f w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private def archCenterLinear : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ × logSpace K where
  toFun f := (archTotal K f, fun w => (mult w.val : ℝ) *
    (f w.val - archTotal K f / (Module.finrank ℚ K : ℝ)))
  map_add' f g := by
    refine Prod.ext (map_add (archTotal K) f g) ?_
    funext w
    change (mult w.val : ℝ) * ((f w.val + g w.val) -
      archTotal K (f + g) / (Module.finrank ℚ K : ℝ)) =
      (mult w.val : ℝ) * (f w.val - archTotal K f / (Module.finrank ℚ K : ℝ)) +
      (mult w.val : ℝ) * (g w.val - archTotal K g / (Module.finrank ℚ K : ℝ))
    rw [map_add]
    ring
  map_smul' a f := by
    refine Prod.ext (map_smul (archTotal K) a f) ?_
    funext w
    change (mult w.val : ℝ) * (a * f w.val -
      archTotal K (a • f) / (Module.finrank ℚ K : ℝ)) =
      a * ((mult w.val : ℝ) * (f w.val - archTotal K f / (Module.finrank ℚ K : ℝ)))
    rw [map_smul, smul_eq_mul]
    ring

private theorem archCenter_injective : Function.Injective (archCenterLinear K) := by
  intro f g h
  have ht : archTotal K f = archTotal K g := congrArg Prod.fst h
  have ho (w : InfinitePlace K) (hw : w ≠ w₀) : f w = g w := by
    have hh := congrFun (congrArg Prod.snd h) ⟨w, hw⟩
    change (mult w : ℝ) * (f w - archTotal K f / (Module.finrank ℚ K : ℝ)) =
      (mult w : ℝ) * (g w - archTotal K g / (Module.finrank ℚ K : ℝ)) at hh
    rw [ht] at hh
    have he := mul_left_cancel₀ (mult_coe_ne_zero (w := w)) hh
    linarith only [he]
  funext w
  by_cases hw : w = w₀
  · subst w
    change (∑ v : InfinitePlace K, (mult v : ℝ) * f v) =
      ∑ v : InfinitePlace K, (mult v : ℝ) * g v at ht
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun v : InfinitePlace K => (mult v : ℝ) * f v) w₀,
        Fintype.sum_eq_add_sum_subtype_ne (fun v : InfinitePlace K => (mult v : ℝ) * g v) w₀] at ht
    have hs : (∑ v : {v : InfinitePlace K // v ≠ w₀}, (mult v.val : ℝ) * f v.val) =
        ∑ v : {v : InfinitePlace K // v ≠ w₀}, (mult v.val : ℝ) * g v.val :=
      Finset.sum_congr rfl (fun v _ => congrArg ((mult v.val : ℝ) * ·) (ho v.val v.property))
    rw [hs] at ht
    exact mul_left_cancel₀ mult_coe_ne_zero (add_right_cancel ht)
  · exact ho w hw

private def archCenter : (InfinitePlace K → ℝ) ≃L[ℝ] ℝ × logSpace K :=
  ((archCenterLinear K).linearEquivOfInjective (archCenter_injective K) (by
    rw [Module.finrank_prod, CommSemiring.finrank_self, NumberField.Units.finrank_eq_rank,
      Module.finrank_fintype_fun_eq_card, NumberField.Units.rank]
    have hp : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    omega)).toContinuousLinearEquiv

def archChart : (ℝ × logSpace K) ≃L[ℝ] PlaceVector K :=
  (archCenter K).symm.trans (placeSplit K)

theorem archChart_weight (p : ℝ × logSpace K) : placeWeight (archChart K p) = p.1 := by
  change placeWeight (placeVector ((archCenter K).symm p)) = p.1
  rw [placeWeight_eq]
  exact congrArg Prod.fst ((archCenter K).apply_symm_apply p)

private theorem archChart_coord (f : InfinitePlace K → ℝ) :
    (archChart K).symm (placeVector f) =
      (archTotal K f, fun w => (mult w.val : ℝ) *
        (f w.val - archTotal K f / (Module.finrank ℚ K : ℝ))) := by
  change archCenter K ((placeSplit K).symm (placeSplit K f)) = _
  exact congrArg (archCenter K) ((placeSplit K).symm_apply_apply f)

theorem chart_unit (e : (𝓞 K)ˣ) :
    (archChart K).symm (unitPlaceVector e) =
      (0, NumberField.Units.logEmbedding K (Additive.ofMul e)) := by
  have ht : archTotal K (fun w => Real.log (w (e : K))) = 0 :=
    NumberField.Units.sum_mult_mul_log e
  rw [unitPlaceVector, archChart_coord, ht]
  simp only [zero_div, sub_zero] <;> rfl

theorem archChart_real (t : ℝ) :
    archChart K (t, 0) = placeVector (fun _ : InfinitePlace K =>
      t / (Module.finrank ℚ K : ℝ)) := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Module.finrank ℚ K from Module.finrank_pos).ne'
  have ht : archTotal K (fun _ => t / (Module.finrank ℚ K : ℝ)) = t := by
    change (∑ w : InfinitePlace K, (mult w : ℝ) * (t / (Module.finrank ℚ K : ℝ))) = t
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq, mul_comm, div_mul_cancel₀ _ hd]
  apply (archChart K).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, archChart_coord, ht]
  refine Prod.ext rfl ?_
  funext w
  simp only [Pi.zero_apply, sub_self, mul_zero]

end
end FrontierPrime.Expanded
