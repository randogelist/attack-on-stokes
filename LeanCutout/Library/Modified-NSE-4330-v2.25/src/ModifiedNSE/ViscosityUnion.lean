import ModifiedNSE.DimensionCoverage
import ModifiedNSE.LatticeMoments
import ModifiedNSE.GalerkinExistence
import ModifiedNSE.CoefficientCriterion

/-! The viscosity may depend on the dimension and the original physical datum.
The bound below applies to every finite projection with the prescribed initial
coefficients, with a single constant for all cutoffs and all forward times. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ModifiedNSE.ViscosityUnion
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

variable {d : ℕ}

private theorem frequencyWeight_le (k : Mode d) :
    frequencyWeight k ≤ (2 * Real.pi) ^ (d - 1) * (LatticeMoments.wienerWeight d k) ^ 2 := by
  let r : ℝ := ∑ j : Fin d, |(k j : ℝ)|
  have hr : 0 ≤ r := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hs : Real.sqrt (latticeSq k : ℝ) ≤ r := by
    apply (Real.sqrt_le_left hr).mpr
    dsimp only [r, latticeSq]
    push_cast
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j : Fin d => |(k j : ℝ)|)
        (fun j _ => abs_nonneg _))
  have ho : 1 ≤ 1 + r := by linarith
  have hw : 1 ≤ (1 + r) ^ d := one_le_pow₀ ho
  have hbound : (Real.sqrt (latticeSq k : ℝ)) ^ (d - 1) ≤ ((1 + r) ^ d) ^ 2 := by
    calc
      _ ≤ (1 + r) ^ (d - 1) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [hs]) _
      _ ≤ (1 + r) ^ d := pow_le_pow_right₀ ho (Nat.sub_le d 1)
      _ ≤ _ := by nlinarith only [hw, sq_nonneg ((1 + r) ^ d - 1)]
  rw [frequencyWeight, mul_pow]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

private theorem spectralSquare_le_X (N : ℕ) (v : Coeff d) :
    spectralSquare (unitModes d N) v ≤
      (2 * Real.pi) ^ (d - 1) * (Wiener.X N (LatticeMoments.wienerWeight d) v) ^ 2 := by
  let w : Mode d → ℝ := LatticeMoments.wienerWeight d
  let c := (2 * Real.pi) ^ (d - 1)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hw (k : Mode d) : 0 ≤ w k := LatticeMoments.weight_nonneg d k
  have hmass (k : Mode d) : 0 ≤ Wiener.mass v k := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hone (k : Mode d) :
      (∑ i : Fin d, frequencyWeight k * Complex.normSq (v k i)) ≤ c * (w k * Wiener.mass v k) ^ 2 := by
    simp only [Complex.normSq_eq_norm_sq, ← Finset.mul_sum]
    have hsq : (∑ i : Fin d, ‖v k i‖ ^ 2) ≤ (Wiener.mass v k) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (v k i))
    calc
      _ ≤ (c * (w k) ^ 2) * (Wiener.mass v k) ^ 2 :=
        mul_le_mul (frequencyWeight_le k) hsq (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (mul_nonneg hc (sq_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ unitModes d N, c * (w k * Wiener.mass v k) ^ 2 :=
      Finset.sum_le_sum (fun k _ => hone k)
    _ = c * ∑ k ∈ unitModes d N, (w k * Wiener.mass v k) ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => mul_nonneg (hw k) (hmass k))) hc

/-- The weighted absolute Fourier moment of the actual initial field. -/
def initialMoment (a : Physical.Field d) : ℝ :=
  ∑ i : Fin d, ∑' k : Mode d, LatticeMoments.wienerWeight d k * ‖Physical.coeff a k i‖

theorem initialMoment_nonneg (a : Physical.Field d) : 0 ≤ initialMoment a :=
  Finset.sum_nonneg (fun i _ => tsum_nonneg (fun k =>
    mul_nonneg (LatticeMoments.weight_nonneg d k) (norm_nonneg _)))

theorem initial_X_le (a : Physical.Field d) (ha : Periodic.Admissible a) (N : ℕ) :
    Wiener.X N (LatticeMoments.wienerWeight d) (Physical.coeff a) ≤ initialMoment a := by
  unfold Wiener.X Wiener.mass initialMoment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun i _ =>
    (LatticeMoments.physical_moment_summable a ha d i).sum_le_tsum _ (fun k _ =>
      mul_nonneg (LatticeMoments.weight_nonneg d k) (norm_nonneg _)))

/-- A viscosity threshold depending only on the dimension and the initial datum. -/
def viscosityThreshold (a : Physical.Field d) : ℝ := Wiener.C d * initialMoment a

theorem all_cutoffs_bound (a : Physical.Field d) (ha : Periodic.Admissible a)
    (ν : ℝ) (hν : 0 ≤ ν) (hlarge : viscosityThreshold a ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    spectralSquare (unitModes d N) (g.coeff N t) ≤
      (2 * Real.pi) ^ (d - 1) * initialMoment a ^ 2 := by
  have hX := Wiener.uniform_X g (LatticeMoments.wienerWeight d)
    (LatticeMoments.weight_nonneg d) (LatticeMoments.weight_add_le d)
    hν (show Wiener.C d * initialMoment a ≤ ν from hlarge) (initial_X_le a ha) N ht
  apply (spectralSquare_le_X N (g.coeff N t)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (Wiener.X_nonneg N _ _ (LatticeMoments.weight_nonneg d)) hX 2

/-- Real torus fields have conjugate-symmetric Fourier coefficients. -/
theorem physical_reality (a : Physical.Field d) (k : Mode d) (i : Fin d) :
    Physical.coeff a (-k) i = star (Physical.coeff a k i) := by
  unfold Physical.coeff UnitAddTorus.mFourierCoeff
  simp only [neg_neg, smul_eq_mul, Complex.star_def]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [UnitAddTorus.mFourier_neg]

/-- The physical data class on the unit d-torus. -/
def smoothData (d : ℕ) : Set (Physical.Field d) := {a | Periodic.Admissible a}

/-- Membership uses an actual Galerkin evolution and the dimension's original
cofinal multiplier bound on every finite positive integer horizon. -/
def fourierClass (d : ℕ) (ν : ℝ) : Set (Physical.Field d) :=
  {a | Periodic.Admissible a ∧ ∃ g : PeriodicGalerkinTower ν (Physical.coeff a),
    ∀ h : ℕ, CoefficientCriterion.BoundedOn (unitModes d) g.coeff ((h : ℝ) + 1)}

/-- The unnormalized multiplier class agrees with the existing normalized
Fourier-finiteness predicate, using only positivity of the viscosity. -/
theorem mem_fourierClass_iff_normalized {a : Physical.Field d} {ν : ℝ} (hν : 0 < ν) :
    a ∈ fourierClass d ν ↔ Periodic.Admissible a ∧
      ∃ g : PeriodicGalerkinTower ν (Physical.coeff a), Periodic.FourierFinite g := by
  have each (g : PeriodicGalerkinTower ν (Physical.coeff a)) (h : ℕ) :
      CoefficientCriterion.BoundedOn (unitModes d) g.coeff ((h : ℝ) + 1) ↔
      WindowComparison.normalizedPeak (Periodic.cutoffCharge g) ν ((h : ℝ) + 1) < ⊤ := by
    let H := (h : ℝ) + 1
    have hH : 0 < H := by dsimp only [H]; positivity
    have he : CoefficientCriterion.BoundedOn (unitModes d) g.coeff H ↔
        WindowComparison.peakLimit (Periodic.cutoffCharge g) H < ⊤ :=
      (CoefficientCriterion.boundedOn_iff _ _ _).trans
        (cofinalPeakBound_iff_liminf_lt_top (modes := unitModes d) (c := g.coeff) H)
    have hpos : 0 < Real.sqrt H / (ν * Real.sqrt ν) :=
      div_pos (Real.sqrt_pos.2 hH) (mul_pos hν (Real.sqrt_pos.2 hν))
    apply he.trans
    exact ⟨fun hlim => ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlim,
      fun hb => ENNReal.lt_top_of_mul_ne_top_right hb.ne (ENNReal.ofReal_pos.mpr hpos).ne'⟩
  constructor
  · rintro ⟨ha, g, hg⟩
    exact ⟨ha, g, fun n => (each g n).mp (hg n)⟩
  · rintro ⟨ha, g, hg⟩
    exact ⟨ha, g, fun n => (each g n).mpr (hg n)⟩

theorem mem_fourierClass_of_large (a : Physical.Field d) (ha : Periodic.Admissible a)
    (ν : ℝ) (hν : 0 < ν) (hlarge : viscosityThreshold a ≤ ν) :
    a ∈ fourierClass d ν := by
  obtain ⟨g⟩ := periodicGalerkinTower_nonempty hν.le (Physical.coeff a)
    (physical_reality a) (DimensionInitial.physical_coeff_solenoidal a ha)
  refine ⟨ha, g, fun h => (CoefficientCriterion.boundedOn_iff _ _ _).mpr ?_⟩
  exact cofinalPeakBound_of_peakBound
    ⟨(2 * Real.pi) ^ (d - 1) * initialMoment a ^ 2,
      fun N t ht _ => all_cutoffs_bound a ha ν hν.le hlarge g N t ht⟩

/-- For every finite dimension, the union over positive viscosities of the
evolving Fourier classes is exactly the whole smooth solenoidal zero-mean class. -/
theorem iUnion_fourierClass_eq_smoothData (d : ℕ) :
    (⋃ v : {ν : ℝ // 0 < ν}, fourierClass d v.val) = smoothData d := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro ν a ha
    exact ha.1
  · intro a ha
    have hnonneg : 0 ≤ viscosityThreshold a :=
      mul_nonneg (Wiener.C_pos d).le (initialMoment_nonneg a)
    let ν := viscosityThreshold a + 1
    have hν : 0 < ν := by dsimp only [ν]; linarith
    have ht : viscosityThreshold a < ν := by dsimp only [ν]; linarith
    exact Set.mem_iUnion.mpr ⟨⟨ν, hν⟩, mem_fourierClass_of_large a ha ν hν ht.le⟩

end
end ModifiedNSE.ViscosityUnion
