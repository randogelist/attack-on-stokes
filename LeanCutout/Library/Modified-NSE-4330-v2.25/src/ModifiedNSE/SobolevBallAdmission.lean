import ModifiedNSE.PhysicalViscosityUnion

/-! Comparison of an integer-order homogeneous Sobolev ball with the absolute
Fourier moment used to rescale physical solutions. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section
open scoped BigOperators

variable {d : ℕ}

/-- A squared homogeneous Sobolev partial sum in the dimensionless
integer-frequency convention. The derivative factor on the unit torus is 2π. -/
def homogeneousSobolevPartial (m : ℕ) (a : Physical.Field d) (S : Finset (Mode d)) : ℝ :=
  ∑ i : Fin d, ∑ k ∈ S,
    ((Real.sqrt (latticeSq k : ℝ)) ^ m * ‖Physical.coeff a k i‖) ^ 2

private theorem homogeneous_weight_le_wiener (m : ℕ) (k : Mode d) :
    (Real.sqrt (latticeSq k : ℝ)) ^ m ≤ LatticeMoments.wienerWeight m k := by
  let r : ℝ := ∑ j : Fin d, |(k j : ℝ)|
  have hr : 0 ≤ r := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hs : Real.sqrt (latticeSq k : ℝ) ≤ r := by
    apply (Real.sqrt_le_left hr).mpr
    dsimp only [r, latticeSq]
    push_cast
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin d => |(k j : ℝ)|)
        (fun j _ => abs_nonneg _))
  change (Real.sqrt (latticeSq k : ℝ)) ^ m ≤ (1 + r) ^ m
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [hs]) m

/-- One absolutely convergent initial Fourier moment controls every finite
partial sum of the squared homogeneous Sobolev norm. -/
theorem homogeneousSobolevPartial_le (m : ℕ) (a : Physical.Field d)
    (ha : Periodic.Admissible a) (S : Finset (Mode d)) :
    homogeneousSobolevPartial m a S ≤ (AllOrderMoments.initialMoment m a) ^ 2 := by
  let b := fun (i : Fin d) (k : Mode d) => LatticeMoments.wienerWeight m k * ‖Physical.coeff a k i‖
  have hb (i : Fin d) (k : Mode d) : 0 ≤ b i k :=
    mul_nonneg (LatticeMoments.weight_nonneg m k) (norm_nonneg _)
  have hsum (i : Fin d) : (∑ k ∈ S, b i k) ≤ ∑' k : Mode d, b i k :=
    (LatticeMoments.physical_moment_summable a ha m i).sum_le_tsum S (fun k _ => hb i k)
  have hmass (i : Fin d) : 0 ≤ ∑ k ∈ S, b i k :=
    Finset.sum_nonneg fun k _ => hb i k
  calc
    _ ≤ ∑ i : Fin d, ∑ k ∈ S, (b i k) ^ 2 := by
      unfold homogeneousSobolevPartial
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      exact pow_le_pow_left₀
        (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) m) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (homogeneous_weight_le_wiener m k) (norm_nonneg _)) 2
    _ ≤ ∑ i : Fin d, (∑ k ∈ S, b i k) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => hb i k)
    _ ≤ (∑ i : Fin d, ∑ k ∈ S, b i k) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hmass i)
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hmass i)
      (show (∑ i : Fin d, ∑ k ∈ S, b i k) ≤ AllOrderMoments.initialMoment m a from
        Finset.sum_le_sum (fun i _ => hsum i)) 2

/-- A strict homogeneous Sobolev ball, expressed by a common radius for
all finite sums of nonzero frequencies. -/
def HomogeneousSobolevSmall (m : ℕ) (ε : ℝ) (a : Physical.Field d) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < ε ∧ ∀ S : Finset (Mode d), 0 ∉ S →
    homogeneousSobolevPartial m a S ≤ r ^ 2

theorem unitSmallData_of_homogeneousSobolev {m : ℕ} {ε : ℝ}
    (small : ∀ a : Physical.Field d, Periodic.Admissible a →
      HomogeneousSobolevSmall m ε a → Periodic.Regular 1 a) : UnitSmallData d m ε := by
  intro a ha h
  exact small a ha ⟨AllOrderMoments.initialMoment m a, AllOrderMoments.initialMoment_nonneg a m,
    h, fun S _ => homogeneousSobolevPartial_le m a ha S⟩

/-- Unit-viscosity classical regularity on one positive homogeneous Sobolev
ball implies the physical viscosity-union equality in that dimension. -/
theorem monster_theorem_regular_of_homogeneousSobolev (d m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (small : ∀ a : Physical.Field d, Periodic.Admissible a →
      HomogeneousSobolevSmall m ε a → Periodic.Regular 1 a) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      ViscosityUnion.smoothData d :=
  monster_theorem_regular_of_unit_small_data d m hε (unitSmallData_of_homogeneousSobolev small)

end
end ModifiedNSE
