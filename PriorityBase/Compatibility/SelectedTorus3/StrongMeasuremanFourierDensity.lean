import StrongMeasuremanFieldLawCore
import StrongMeasuremanGaussianExpansion

/-! # Deterministic Fourier approximation in the smooth torus code

The native Fourier moments of a smooth physical field control the series in
every jet seminorm. Pointwise reconstruction then identifies its sum in the
original closed space of periodic smooth data.
-/

open Filter MeasureTheory Measureman ModifiedNSE Set
open scoped Topology

namespace StrongMeasureman.TorusGaussian

open TorusModes

private theorem sobolevWeight_le_wiener (k : Frequency) (n : ℕ) :
    (1 + 4 * Real.pi ^ 2 * normSq k) ^ n ≤
      (1 + 4 * Real.pi ^ 2) ^ n * LatticeMoments.wienerWeight (2*n) k := by
  let L : ℝ := ∑ i, |(k i : ℝ)|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : normSq k ≤ L^2 := by
    simpa [normSq, L, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |(k i : ℝ)|)
        (fun i _ ↦ abs_nonneg _)
  have hc : 0 ≤ 4 * Real.pi^2 := by positivity
  have hn : 0 ≤ normSq k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 1 + 4 * Real.pi^2 * normSq k ≤ (1 + 4 * Real.pi^2) * (1+L)^2 := by
    calc
      _ ≤ (1+L)^2 + (4 * Real.pi^2) * (1+L)^2 :=
        add_le_add (by nlinarith [sq_nonneg L]) (mul_le_mul_of_nonneg_left (by nlinarith) hc)
      _ = _ := by ring
  simpa only [mul_pow, LatticeMoments.wienerWeight, pow_mul, L] using
    pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 4 * Real.pi^2 * normSq k) hb n

/-- All Sobolev weights of the native physical Fourier coefficients are ℓ¹,
including after restriction to the half-lattice and repetition over real modes. -/
theorem summable_physical_coefficient_mass (a : Physical.Field 3) (ha : Periodic.Admissible a) (n : ℕ) :
    Summable (fun j : Index ↦ (1 + 4 * Real.pi^2 * normSq j.1.1)^n *
      (∑ i : Fin 3, ‖Physical.coeff a j.1.1 i‖)) := by
  let W (k : Frequency) := (1 + 4 * Real.pi^2 * normSq k)^n
  let mass (k : Frequency) := ∑ i : Fin 3, ‖Physical.coeff a k i‖
  have hW (k : Frequency) : 0 ≤ W k := by
    have h : 0 ≤ normSq k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp [W]; positivity
  have hmass (k : Frequency) : 0 ≤ mass k := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcomp (i : Fin 3) : Summable (fun k : Frequency ↦ W k * ‖Physical.coeff a k i‖) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW k) (norm_nonneg _)) (fun k ↦ ?_)
      ((LatticeMoments.physical_moment_summable a ha (2*n) i).mul_left ((1+4*Real.pi^2)^n))
    simpa only [W, mul_assoc] using mul_le_mul_of_nonneg_right (sobolevWeight_le_wiener k n)
      (norm_nonneg (Physical.coeff a k i))
  have hs : Summable (fun k : Frequency ↦ W k * mass k) := by
    simpa only [mass, Finset.mul_sum] using summable_sum (s := Finset.univ) (fun i _ ↦ hcomp i)
  have hh : Summable (fun k : HalfLattice ↦ W k.val * mass k.val) :=
    hs.comp_injective Subtype.val_injective
  have htags : Summable (fun _ : Fin 2 × Bool ↦ (1 : ℝ)) := (hasSum_fintype _).summable
  simpa only [Function.comp_apply, mul_one] using hh.mul_of_nonneg htags
    (fun k ↦ mul_nonneg (hW k.val) (hmass k.val)) (fun _ ↦ zero_le_one)

/-- A real expansion dominated by the absolute componentwise physical coefficients
converges in the full smooth code. -/
theorem summable_gaussianMode_of_coeff_bound (a : Physical.Field 3) (ha : Periodic.Admissible a)
    (c : Index → ℝ) (C : ℝ)
    (hc : ∀ j, |c j| ≤ C * ∑ i : Fin 3, ‖Physical.coeff a j.1.1 i‖) :
    Summable (fun j ↦ c j • gaussianMode j) := by
  apply summable_modes_of_sobolev_abs
  intro n
  let W (j : Index) := (1 + 4 * Real.pi^2 * normSq j.1.1)^n
  have hW (j : Index) : 0 ≤ W j := by
    have h : 0 ≤ normSq j.1.1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp [W]; positivity
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hW j) (abs_nonneg _)) (fun j ↦ ?_)
    ((summable_physical_coefficient_mass a ha n).mul_left C)
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hc j) (hW j)

private def evalField (x : Periodic.Torus 3) : periodicSmoothData 3 →L[ℝ] Vector :=
  { toFun := fun a ↦ a.val.1 x
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_fst.comp continuous_subtype_val).eval continuous_const }

/-- Pointwise reconstruction of the physical field determines all coordinates
of a convergent series, including its lifted derivative jets. -/
theorem hasSum_code_of_pointwise (a : periodicSmoothData 3) (c : Index → ℝ)
    (hs : Summable (fun j ↦ c j • gaussianMode j))
    (hpoint : ∀ x : Periodic.Torus 3,
      HasSum (fun j : Index ↦ c j • wave j.1.1 j.2.1 j.2.2 x) (a.val.1 x)) :
    HasSum (fun j ↦ c j • gaussianMode j) a := by
  have H := hs.hasSum
  have E (x : Periodic.Torus 3) :
      evalField x (∑' j, c j • gaussianMode j) = a.val.1 x := by
    apply HasSum.unique _ (hpoint x)
    refine ((evalField x).hasSum H).congr_fun fun j ↦ ?_
    rw [map_smul]
    exact congrArg (c j • ·) (congrFun (codedWave_field _ _ _ _) x).symm
  have eq := (existsUnique_periodicSmoothData _ (admissible_of_periodicSmoothData a)).unique
    (funext E) (show ⇑a.val.1 = a.val.1 from rfl)
  exact eq ▸ H

theorem mem_closure_span_of_hasSum (a : periodicSmoothData 3) (c : Index → ℝ)
    (h : HasSum (fun j ↦ c j • gaussianMode j) a) :
    a ∈ closure (↑(Submodule.span ℝ (range gaussianMode)) : Set (periodicSmoothData 3)) := by
  apply isClosed_closure.mem_of_tendsto h
  exact Eventually.of_forall fun s ↦ subset_closure (Submodule.sum_mem _ (fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))))

/-- The actual real Fourier coefficients reconstruct every smooth periodic
solenoidal mean-zero datum in its original Fréchet topology. -/
theorem hasSum_real_gaussianMode (a : periodicSmoothData 3) :
    HasSum (fun j : Index ↦ TorusExpansion.realCoefficient a.val.1 j • gaussianMode j) a := by
  have ha := admissible_of_periodicSmoothData a
  apply hasSum_code_of_pointwise
  · exact summable_gaussianMode_of_coeff_bound a.val.1 ha _ (Real.sqrt 2)
      (TorusExpansion.abs_realCoefficient_le a.val.1)
  · exact TorusExpansion.hasSum_real_expansion a.val.1 ha

/-- Finite real combinations of the specified half-lattice modes are dense in
the smooth field topology, including convergence of every derivative order. -/
theorem dense_span_gaussianMode :
    Dense (↑(Submodule.span ℝ (range gaussianMode)) : Set (periodicSmoothData 3)) := by
  intro a
  exact mem_closure_span_of_hasSum a _ (hasSum_real_gaussianMode a)

end StrongMeasureman.TorusGaussian
