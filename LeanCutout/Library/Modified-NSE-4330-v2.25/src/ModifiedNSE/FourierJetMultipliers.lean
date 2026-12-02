import ModifiedNSE.FourierTimeJets

/-! Polynomial Fourier multipliers preserve every available forward time jet. -/
set_option autoImplicit false

namespace ModifiedNSE.FourierTimeJets
open FourierRapid LatticeMoments
open scoped BigOperators
variable {d : ℕ}

theorem smoothTo_multiplier (r : Mode d → ℂ) (s : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ k, ‖r k‖ ≤ A * wienerWeight s k)
    (n : ℕ) {x : ℝ → Coeff d} (hx : SmoothTo n x) :
    SmoothTo n (fun t k i => r k * x t k i) := by
  apply smoothTo_map (fun z k i => r k * z k i) _ _ _ n hx
  · intro z hz m
    obtain ⟨B, hB, hb⟩ := hz (m + s)
    refine ⟨A * B, mul_nonneg hA hB, ?_⟩
    intro t ht k i
    change wienerWeight m k * ‖r k * z t k i‖ ≤ A * B
    rw [norm_mul]
    calc
      _ ≤ wienerWeight m k * ((A * wienerWeight s k) * ‖z t k i‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)) (weight_nonneg _ _)
      _ = A * (wienerWeight (m+s) k * ‖z t k i‖) := by rw [weight_orders_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb t ht k i) hA
  · exact fun z hz k i => continuousOn_const.mul (hz k i)
  · exact fun z y hy k i t ht => (hy k i t ht).const_mul (r k)

theorem smoothTo_diffusive (ν : ℝ) (n : ℕ) {x : ℝ → Coeff d} (hx : SmoothTo n x) :
    SmoothTo n (fun t k i => -((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ) *
      x t k i) := by
  apply smoothTo_multiplier _ 2 |ν * (2 * Real.pi) ^ 2| (abs_nonneg _) _ n hx
  intro k
  let L := ∑ j : Fin d, |(k j : ℝ)|
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hn : (0 : ℤ) ≤ latticeSq k := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hnR : (0 : ℝ) ≤ (latticeSq k : ℝ) := by exact_mod_cast hn
  have hsq : (latticeSq k : ℝ) ≤ L ^ 2 := by
    unfold latticeSq L
    push_cast
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j : Fin d => |(k j : ℝ)|) (fun j _ => abs_nonneg _))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnR]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change (latticeSq k : ℝ) ≤ (1 + L) ^ 2
  nlinarith

end ModifiedNSE.FourierTimeJets
