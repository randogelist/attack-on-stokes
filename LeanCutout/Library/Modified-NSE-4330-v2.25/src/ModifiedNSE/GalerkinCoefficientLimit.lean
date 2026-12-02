import ModifiedNSE.CoefficientTimeControl
import ModifiedNSE.AllOrderMoments
import ModifiedNSE.InitialEnergy
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A simultaneous cofinal limit of the Fourier coefficients of a Galerkin tower. -/

set_option autoImplicit false

namespace ModifiedNSE.GalerkinCoefficientLimit
noncomputable section

open Filter Metric MeasureTheory
open scoped Topology BigOperators NNReal ENNReal

variable {d : ℕ} {ν : ℝ} {a : Coeff d}

/-- One cofinal ultrafilter is used for all components, modes and times. -/
def cutoffs : Ultrafilter ℕ := Ultrafilter.of atTop

theorem cutoffs_le_atTop : (cutoffs : Filter ℕ) ≤ atTop :=
  Ultrafilter.of_le atTop

def coeff (g : PeriodicGalerkinTower ν a) (t : ℝ) : Coeff d :=
  fun k i => limUnder (cutoffs : Filter ℕ) (fun N => g.coeff N t k i)

/-- A cutoff-uniform complex norm bound gives an actual limit at that coordinate. -/
theorem tendsto_coeff_of_bound (g : PeriodicGalerkinTower ν a)
    (t : ℝ) (k : Mode d) (i : Fin d) {A : ℝ}
    (h : ∀ N : ℕ, ‖g.coeff N t k i‖ ≤ A) :
    Tendsto (fun N => g.coeff N t k i) (cutoffs : Filter ℕ) (𝓝 (coeff g t k i)) := by
  let f : ℕ → ℂ := fun N => g.coeff N t k i
  have hmem : closedBall (0 : ℂ) A ∈ Ultrafilter.map f cutoffs := by
    apply Ultrafilter.mem_map.mpr
    change ∀ᶠ N : ℕ in (cutoffs : Filter ℕ), f N ∈ closedBall (0 : ℂ) A
    exact Filter.Eventually.of_forall (fun N => by
      change f N ∈ closedBall (0 : ℂ) A
      rw [mem_closedBall, dist_zero_right]
      exact h N)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) A).ultrafilter_le_nhds' _ hmem
  change Tendsto f (cutoffs : Filter ℕ) (𝓝 (limUnder (cutoffs : Filter ℕ) f))
  exact tendsto_nhds_limUnder ⟨z, (show Tendsto f (cutoffs : Filter ℕ) (𝓝 z) from hz)⟩

/-- A finite set can include omitted frequencies since their coefficients vanish. -/
theorem partialMoment_le_X (g : PeriodicGalerkinTower ν a) (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (w : Mode d → ℝ) (hw : ∀ k, 0 ≤ w k) (s : Finset (Mode d)) :
    (∑ k ∈ s, w k * Wiener.mass (g.coeff N t) k) ≤ Wiener.X N w (g.coeff N t) := by
  classical
  unfold Wiener.X
  calc
    _ ≤ ∑ k ∈ s ∪ unitModes d N, w k * Wiener.mass (g.coeff N t) k :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun k _ _ => mul_nonneg (hw k) (Wiener.mass_nonneg _ k))
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro k _ hk
      simp [Wiener.mass, g.support N t ht k hk]

theorem weighted_tsum_of_limit (g : PeriodicGalerkinTower ν a) {t : ℝ} (ht : 0 ≤ t)
    (hlim : ∀ k i, Tendsto (fun N => g.coeff N t k i) (cutoffs : Filter ℕ)
      (𝓝 (coeff g t k i))) (w : Mode d → ℝ) (hw : ∀ k, 0 ≤ w k) {A : ℝ}
    (hX : ∀ N, Wiener.X N w (g.coeff N t) ≤ A) :
    Summable (fun k => w k * Wiener.mass (coeff g t) k) ∧
      (∑' k, w k * Wiener.mass (coeff g t) k) ≤ A := by
  have partialBound (s : Finset (Mode d)) : (∑ k ∈ s, w k * Wiener.mass (coeff g t) k) ≤ A := by
    have hm (k : Mode d) : Tendsto (fun N => Wiener.mass (g.coeff N t) k)
        (cutoffs : Filter ℕ) (𝓝 (Wiener.mass (coeff g t) k)) :=
      tendsto_finsetSum Finset.univ (fun i _ => (hlim k i).norm)
    apply le_of_tendsto' (tendsto_finsetSum s (fun k _ => (hm k).const_mul (w k)))
    intro N
    exact (partialMoment_le_X g N ht w hw s).trans (hX N)
  have hn (k : Mode d) : 0 ≤ w k * Wiener.mass (coeff g t) k := mul_nonneg (hw k) (Wiener.mass_nonneg (coeff g t) k)
  exact ⟨summable_of_sum_le hn partialBound, Real.tsum_le_of_sum_le hn partialBound⟩

/-- For every nonzero mode the integer boxes and the ball constraint eventually include it. -/
theorem eventually_mem_unitModes {k : Mode d} (hk : k ≠ 0) :
    ∀ᶠ N : ℕ in atTop, k ∈ unitModes d N := by
  classical
  let R := ∑ j, (k j).natAbs
  filter_upwards [eventually_ge_atTop (R + (latticeSq k).natAbs)] with N hN
  have hc (j : Fin d) : |k j| ≤ (N : ℤ) := by
    have hj : (k j).natAbs ≤ R := Finset.single_le_sum
      (fun i _ => Nat.zero_le ((k i).natAbs)) (Finset.mem_univ j)
    have h : (k j).natAbs ≤ N := by omega
    simpa only [Int.natCast_natAbs] using (show ((k j).natAbs : ℤ) ≤ (N : ℤ) by exact_mod_cast h)
  have hsq : latticeSq k ≤ (N : ℤ) ^ 2 := by
    have h : (latticeSq k).natAbs ≤ N := by omega
    have h' : |latticeSq k| ≤ (N : ℤ) := by
      simpa only [Int.natCast_natAbs] using
        (show ((latticeSq k).natAbs : ℤ) ≤ (N : ℤ) by exact_mod_cast h)
    exact (le_abs_self _).trans (h'.trans (Int.le_self_sq _))
  unfold unitModes
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  let q (j : Fin d) : Fin (2 * N + 1) :=
    ⟨(k j + (N : ℤ)).toNat, by have ⟨hl, hu⟩ := abs_le.mp (hc j); omega⟩
  refine ⟨⟨q, ?_⟩, hk, hsq⟩
  funext j
  change (((k j + (N : ℤ)).toNat : ℤ) - (N : ℤ)) = k j
  have ⟨hl, hu⟩ := abs_le.mp (hc j)
  omega

/-- Every retained nonzero frequency has the original initial coefficient. -/
theorem coeff_initial (g : PeriodicGalerkinTower ν a) {k : Mode d} (hk : k ≠ 0) (i : Fin d) :
    coeff g 0 k i = a k i := by
  have he : (fun N => g.coeff N 0 k i) =ᶠ[(cutoffs : Filter ℕ)] (fun _ => a k i) := by
    exact cutoffs_le_atTop ((eventually_mem_unitModes hk).mono
      (fun N hN => (g.initial N k i).trans (if_pos hN)))
  exact ((tendsto_congr' he).mpr tendsto_const_nhds).limUnder_eq

theorem coeff_zero_mode (g : PeriodicGalerkinTower ν a) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    coeff g t 0 i = 0 := by
  have h (N : ℕ) : g.coeff N t 0 i = 0 :=
    g.support N t ht 0 (by simp [unitModes]) i
  have he : (fun N => g.coeff N t 0 i) =ᶠ[(cutoffs : Filter ℕ)] (fun _ => (0 : ℂ)) :=
    Eventually.of_forall h
  exact ((tendsto_congr' he).mpr tendsto_const_nhds).limUnder_eq

/-- The symmetry and divergence constraints are closed under coordinatewise convergence. -/
theorem coeff_constraints (g : PeriodicGalerkinTower ν a) {t : ℝ} (ht : 0 ≤ t)
    (hlim : ∀ k i, Tendsto (fun N => g.coeff N t k i) (cutoffs : Filter ℕ)
      (𝓝 (coeff g t k i))) :
    (∀ k i, coeff g t (-k) i = star (coeff g t k i)) ∧
    (∀ k, (∑ j : Fin d, (k j : ℂ) * coeff g t k j) = 0) := by
  constructor
  · intro k i
    have hr := (hlim k i).star
    exact tendsto_nhds_unique (hlim (-k) i)
      ((tendsto_congr' (Eventually.of_forall (fun N => g.reality N t ht k i))).mpr hr)
  · intro k
    have hs := tendsto_finsetSum Finset.univ (fun (j : Fin d) _ => (hlim k j).const_mul (k j : ℂ))
    exact tendsto_nhds_unique hs ((tendsto_congr' (Eventually.of_forall
      (fun N => g.solenoidal N t ht k))).mpr tendsto_const_nhds)

/-- At or above the explicit Wiener threshold, every Galerkin tower from the physical datum
converges coefficientwise along the same cofinal filter, and the limit retains its absolute
weighted Fourier moment bound at every nonnegative real time. -/
theorem physical_limit_of_large (a : Physical.Field d) (ha : Periodic.Admissible a)
    {ν : ℝ} (hν : 0 ≤ ν) (hlarge : ViscosityUnion.viscosityThreshold a ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) {t : ℝ} (ht : 0 ≤ t) :
    (∀ k i, Tendsto (fun N => g.coeff N t k i) (cutoffs : Filter ℕ) (𝓝 (coeff g t k i))) ∧
    Summable (fun k => LatticeMoments.wienerWeight d k * Wiener.mass (coeff g t) k) ∧
    (∑' k, LatticeMoments.wienerWeight d k * Wiener.mass (coeff g t) k) ≤
      ViscosityUnion.initialMoment a := by
  let w : Mode d → ℝ := LatticeMoments.wienerWeight d
  have hw (k : Mode d) : 1 ≤ w k := by
    change 1 ≤ (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ d
    apply one_le_pow₀
    have hnon : 0 ≤ ∑ j : Fin d, |(k j : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hX (N : ℕ) : Wiener.X N w (g.coeff N t) ≤ ViscosityUnion.initialMoment a :=
    Wiener.uniform_X g w (LatticeMoments.weight_nonneg d) (LatticeMoments.weight_add_le d)
      hν hlarge (ViscosityUnion.initial_X_le a ha) N ht
  have hlim (k : Mode d) (i : Fin d) :
      Tendsto (fun N => g.coeff N t k i) (cutoffs : Filter ℕ) (𝓝 (coeff g t k i)) := by
    apply tendsto_coeff_of_bound g t k i (A := ViscosityUnion.initialMoment a)
    intro N
    have hc : ‖g.coeff N t k i‖ ≤ Wiener.mass (g.coeff N t) k :=
      Finset.single_le_sum (fun j _ => norm_nonneg (g.coeff N t k j)) (Finset.mem_univ i)
    have hs := partialMoment_le_X g N ht w (LatticeMoments.weight_nonneg d) {k}
    rw [Finset.sum_singleton] at hs
    exact hc.trans ((le_mul_of_one_le_left (Wiener.mass_nonneg _ _) (hw k)).trans (hs.trans (hX N)))
  exact ⟨hlim, weighted_tsum_of_limit g ht hlim w (LatticeMoments.weight_nonneg d) hX⟩

/-- The common limit has the complete initial Fourier trace including the mean mode. -/
theorem physical_coeff_initial (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) : coeff g 0 = Physical.coeff a := by
  classical
  funext k i
  by_cases hk : k = 0
  · subst k
    rw [coeff_zero_mode g le_rfl]
    have hc : (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa only [ENNReal.ofReal_one, one_smul] using
        (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Periodic.Torus d)) =
        MeasureTheory.Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle) := by
      change MeasureTheory.Measure.pi (fun _ : Fin d =>
          (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle)) = _
      rw [hc]
    have hint : MeasureTheory.Integrable a MeasureTheory.volume :=
      (InitialEnergy.continuous_of_admissible ha).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let L : Periodic.Space d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    have hv : (∫ x, L (a x)) = 0 := by
      rw [L.integral_comp_comm hint, ha.2.2, map_zero]
    unfold Physical.coeff UnitAddTorus.mFourierCoeff
    simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
    change (0 : ℂ) = ∫ x, (a x i : ℂ) ∂MeasureTheory.Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)
    rw [← hvol, integral_complex_ofReal]
    change (0 : ℂ) = ((∫ x, L (a x) : ℝ) : ℂ)
    rw [hv, Complex.ofReal_zero]
  · exact coeff_initial g hk i

/-- Every polynomial Fourier moment survives in the same limiting family at a single viscosity. -/
theorem all_orders (a : Physical.Field d) (ha : Periodic.Admissible a) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
      (t : ℝ), 0 ≤ t →
      Summable (fun k => LatticeMoments.wienerWeight m k * Wiener.mass (coeff g t) k) ∧
      (∑' k, LatticeMoments.wienerWeight m k * Wiener.mass (coeff g t) k) ≤ B := by
  obtain ⟨B, hB, hb⟩ := AllOrderMoments.all_orders a ha m
  refine ⟨B, hB, ?_⟩
  intro g t ht
  have hc := (physical_limit_of_large a ha (Monster.viscosity_pos a).le
    (Monster.threshold_le_viscosity a) g ht).1
  exact weighted_tsum_of_limit g ht hc _ (LatticeMoments.weight_nonneg m) (fun N => hb g N t ht)

/-- Time regularity for one limiting coefficient is uniform on the whole forward half-line. -/
theorem lipschitz_of_large (a : Physical.Field d) (ha : Periodic.Admissible a)
    {ν : ℝ} (hν : 0 ≤ ν) (hlarge : ViscosityUnion.viscosityThreshold a ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (k : Mode d) :
    ∃ K : ℝ≥0, ∀ i : Fin d, LipschitzOnWith K (fun t => coeff g t k i) (Set.Ici 0) := by
  obtain ⟨K, hK⟩ := CoefficientTimeControl.lipschitz_of_large a ha ν hν hlarge g k
  refine ⟨K, fun i => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht u hu
  have ht' := (physical_limit_of_large a ha hν hlarge g ht).1 k i
  have hu' := (physical_limit_of_large a ha hν hlarge g hu).1 k i
  exact le_of_tendsto' (ht'.dist hu') (fun N => (hK N i).dist_le_mul t ht u hu)

/-- On every compact time window the Galerkin coefficients converge uniformly along
the common cofinal filter. -/
theorem uniform_on_window (a : Physical.Field d) (ha : Periodic.Admissible a)
    {ν : ℝ} (hν : 0 ≤ ν) (hlarge : ViscosityUnion.viscosityThreshold a ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (k : Mode d) (i : Fin d) (H : ℝ) :
    TendstoUniformlyOn (fun N t => g.coeff N t k i) (fun t => coeff g t k i)
      (cutoffs : Filter ℕ) (Set.Icc 0 H) := by
  let W := Set.Icc (0 : ℝ) H
  letI : CompactSpace W := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → W → ℂ := fun N t => g.coeff N t.val k i
  let f : W → ℂ := fun t => coeff g t.val k i
  obtain ⟨K, hK⟩ := CoefficientTimeControl.lipschitz_of_large a ha ν hν hlarge g k
  have he : Equicontinuous F := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (K : ℝ) * r)
    · have hm : Tendsto (fun r : ℝ => (K : ℝ) * r) (𝓝 (0 : ℝ)) (𝓝 ((K : ℝ) * 0)) :=
        Filter.Tendsto.const_mul (K : ℝ) (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))
      simpa only [mul_zero] using hm
    · intro x y N
      exact (hK N i).dist_le_mul x.val x.property.1 y.val y.property.1
  have hp : Tendsto F (cutoffs : Filter ℕ) (𝓝 f) :=
    tendsto_pi_nhds.mpr (fun x => (physical_limit_of_large a ha hν hlarge g x.property.1).1 k i)
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  exact UniformFun.tendsto_iff_tendstoUniformly.mp
    ((he.tendsto_uniformFun_iff_pi (cutoffs : Filter ℕ) f).mpr hp)

end
end ModifiedNSE.GalerkinCoefficientLimit
