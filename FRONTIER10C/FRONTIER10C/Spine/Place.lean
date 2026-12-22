import FRONTIER10C.Spine.Truncation

/-! A real embedding and a common number field for the finite list of points. -/
set_option autoImplicit false

namespace FRONTIER10C

open NumberField

/-- At the given real embedding, the contribution of the inverse to the
logarithmic height controls the reciprocal of the absolute value. -/
theorem arch_lower (K : Type) [Field K] [NumberField K] (f : K →ₐ[ℚ] ℝ)
    (x : K) (hx : x ≠ 0) : Real.exp (-Height.logHeight₁ x) ≤ |f x| := by
  classical
  let w : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp f.toRingHom)
  have hw : w (x⁻¹) = |f x|⁻¹ := by
    change ‖((f (x⁻¹) : ℝ) : ℂ)‖ = |f x|⁻¹
    rw [Complex.norm_real, Real.norm_eq_abs, map_inv₀, abs_inv]
  have hm : 1 ≤ (w.mult : ℝ) := by
    have hn : 1 ≤ w.mult := InfinitePlace.mult_pos (w := w)
    exact_mod_cast hn
  have hs : Real.log (w (x⁻¹)) ≤ Height.logHeight₁ (x⁻¹) := by
    rw [NumberField.logHeight₁_eq]
    have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v (x⁻¹)) :=
      finsum_nonneg fun _ => Real.posLog_nonneg
    refine le_trans ?_ (le_add_of_nonneg_right hfin)
    calc
      _ ≤ Real.posLog (w (x⁻¹)) := le_max_right _ _
      _ = 1 * Real.posLog (w (x⁻¹)) := (one_mul _).symm
      _ ≤ (w.mult : ℝ) * Real.posLog (w (x⁻¹)) :=
        mul_le_mul_of_nonneg_right hm Real.posLog_nonneg
      _ ≤ _ := Finset.single_le_sum
        (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v (x⁻¹)))
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  rw [hw, Real.log_inv, Height.logHeight₁_inv] at hs
  have hp : 0 < |f x| := abs_pos.mpr fun he => hx (f.injective (he.trans (map_zero f).symm))
  calc
    _ ≤ Real.exp (Real.log |f x|) := Real.exp_monotone (by linarith)
    _ = _ := Real.exp_log hp

/-- Adjoin all the points simultaneously inside the reals. -/
theorem finite_points (s : ℕ) (t : Fin s → Point) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : K →ₐ[ℚ] ℝ) (u : Fin s → K),
      ∀ i, f (u i) = (t i).val := by
  let S : Set ℝ := Set.range (fun i => (t i).val)
  let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have hS : S.Finite := Set.finite_range _
  letI : Finite S := hS.to_subtype
  have hi : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro x ⟨i, rfl⟩
    exact (t i).property.2.2.isIntegral
  letI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := S) hi
  letI : NumberField L := NumberField.of_module_finite ℚ L
  let u : Fin s → L := fun i =>
    ⟨(t i).val, IntermediateField.subset_adjoin ℚ S (show (t i).val ∈ S from ⟨i, rfl⟩)⟩
  exact ⟨L, inferInstance, inferInstance, L.val.toRingHom.toRatAlgHom, u, fun _ => rfl⟩

end FRONTIER10C
