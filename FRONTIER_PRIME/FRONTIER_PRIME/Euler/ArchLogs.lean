import Mathlib

/-! Archimedean coordinates of ideal generators. The order of the real places
and of the complex pairs is fixed independently of the generator. -/
namespace FrontierPrime.Expanded
open NumberField NumberField.InfinitePlace
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type} [Field K] [NumberField K]

abbrev PlaceVector (K : Type) [Field K] [NumberField K] :=
  (Fin (nrRealPlaces K) → ℝ) × (Fin (nrComplexPlaces K) → ℝ)

def placeVector (f : InfinitePlace K → ℝ) : PlaceVector K :=
  (fun i => f (((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm i).val),
   fun j => f (((Fintype.equivFin {w : InfinitePlace K // IsComplex w}).symm j).val))

def placeWeight (v : PlaceVector K) : ℝ :=
  (∑ i, v.1 i) + 2 * (∑ j, v.2 j)

theorem placeWeight_eq (f : InfinitePlace K → ℝ) :
    placeWeight (placeVector f) = ∑ w : InfinitePlace K, (mult w : ℝ) * f w := by
  rw [InfinitePlace.sum_eq_sum_add_sum]
  simp only [placeWeight, placeVector, mult_isReal, mult_isComplex, Nat.cast_one,
    Nat.cast_ofNat, one_mul, Finset.mul_sum]
  exact congrArg₂ (· + ·)
    (Equiv.sum_comp (Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm
      (fun w => f w.val))
    (Equiv.sum_comp (Fintype.equivFin {w : InfinitePlace K // IsComplex w}).symm
      (fun w => 2 * f w.val))

def normalizedLogs (a : K) (C : ℝ) : PlaceVector K :=
  placeVector (fun w => Real.log (w a) - Real.log C / (Module.finrank ℚ K : ℝ))

theorem normalizedLogs_weight {a : K} (ha : a ≠ 0) (C : ℝ) :
    placeWeight (normalizedLogs a C) =
      Real.log ((|Algebra.norm ℚ a| : ℚ) : ℝ) - Real.log C := by
  have hn := congrArg Real.log (prod_eq_abs_norm a)
  have hc (w : InfinitePlace K) (_ : w ∈ Finset.univ) : w a ^ mult w ≠ 0 :=
    pow_ne_zero _ (InfinitePlace.pos_iff.mpr ha).ne'
  rw [Real.log_prod hc] at hn
  simp only [Real.log_pow] at hn
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Module.finrank ℚ K from Module.finrank_pos).ne'
  rw [normalizedLogs, placeWeight_eq]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_mult_eq, hn]
  rw [mul_comm (Module.finrank ℚ K : ℝ), div_mul_cancel₀ _ hd]

theorem normalizedLogs_integer {a : 𝓞 K} (ha : a ≠ 0) (C : ℝ) :
    placeWeight (normalizedLogs (a : K) C) =
      Real.log ((Algebra.norm ℤ a).natAbs : ℝ) - Real.log C := by
  have hn : (a : K) ≠ 0 := (Subalgebra.coe_eq_zero _).not.mpr ha
  refine (normalizedLogs_weight (a := (a : K)) hn C).trans ?_
  rw [Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int] <;> rfl

theorem normalizedLogs_generator {a : 𝓞 K} (ha : a ≠ 0)
    {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (h : (Algebra.norm ℤ a).natAbs = N * M)
    (δ : ℝ) :
    placeWeight (normalizedLogs (a : K) (Real.exp (δ / 2) * M)) =
      Real.log (N : ℝ) - δ / 2 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [normalizedLogs_integer ha, h, Nat.cast_mul, Real.log_mul hn hm,
    Real.log_mul (Real.exp_pos _).ne' hm, Real.log_exp]
  ring

def unitPlaceVector (e : (𝓞 K)ˣ) : PlaceVector K :=
  placeVector (fun w => Real.log (w (e : K)))

theorem unitPlaceVector_weight (e : (𝓞 K)ˣ) : placeWeight (unitPlaceVector e) = 0 := by
  rw [unitPlaceVector, placeWeight_eq]
  exact NumberField.Units.sum_mult_mul_log e

theorem normalizedLogs_unit_mul (e : (𝓞 K)ˣ) {a : K} (ha : a ≠ 0) (C : ℝ) :
    normalizedLogs ((e : K) * a) C = unitPlaceVector e + normalizedLogs a C := by
  have h (w : InfinitePlace K) :
      Real.log (w ((e : K) * a)) - Real.log C / (Module.finrank ℚ K : ℝ) =
        Real.log (w (e : K)) + (Real.log (w a) - Real.log C / (Module.finrank ℚ K : ℝ)) := by
    rw [map_mul, Real.log_mul (NumberField.Units.pos_at_place e w).ne'
      (InfinitePlace.pos_iff.mpr ha).ne', add_sub_assoc]
  exact Prod.ext (funext fun i => h ((Fintype.equivFin
    {w : InfinitePlace K // IsReal w}).symm i).val)
    (funext fun j => h ((Fintype.equivFin {w : InfinitePlace K // IsComplex w}).symm j).val)

end
end FrontierPrime.Expanded
