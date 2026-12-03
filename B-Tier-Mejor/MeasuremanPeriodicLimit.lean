import MeasuremanPeriodicEnergy
import ModifiedNSE.GalerkinCoefficientLimit

open Filter Set ModifiedNSE ModifiedNSE.Wiener ModifiedNSE.GalerkinCoefficientLimit
open scoped Topology NNReal

namespace Measureman

variable {d : ℕ} {a : Physical.Field d} {ν : ℝ}

/-- The fixed physical viscosity determines a nonempty all-orders Galerkin class. -/
theorem periodic_mem_fourierClass (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) : a ∈ AllOrderMoments.fourierClass d ν := by
  obtain ⟨g⟩ := periodicGalerkinTower_nonempty hν.le (Physical.coeff a)
    (ViscosityUnion.physical_reality a) (DimensionInitial.physical_coeff_solenoidal a ha)
  refine ⟨ha,g,fun m => ?_⟩
  obtain ⟨B,hB,H⟩ := periodic_uniform_all_orders a ha hν hs m
  exact ⟨B,hB,H g⟩

private theorem mass_le_cutoff {a₀ : Coeff d} (g : PeriodicGalerkinTower ν a₀) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (k : Mode d) :
    mass (g.coeff N t) k ≤ periodicMass N (g.coeff N t) := by
  simpa only [one_mul,Finset.sum_singleton,X,periodicMass] using
    partialMoment_le_X g N ht (fun _ => 1) (fun _ => zero_le_one) {k}

private theorem component_le_mass (v : Coeff d) (k : Mode d) (i : Fin d) : ‖v k i‖ ≤ mass v k :=
  Finset.single_le_sum (fun j _ => norm_nonneg (v k j)) (Finset.mem_univ i)

/-- The mass bound of order zero controls one time modulus per frequency,
uniform over all cutoffs and velocity components. -/
theorem periodic_mode_lipschitz (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (k : Mode d) : ∃ K : ℝ≥0, ∀ N i, LipschitzOnWith K (fun t => g.coeff N t k i) (Ici 0) := by
  obtain ⟨A,hA,hX⟩ := periodic_uniform_all_orders a ha hν hs 0
  have hB (N : ℕ) {t : ℝ} (ht : 0 ≤ t) : periodicMass N (g.coeff N t) ≤ A := by
    simpa only [periodicMass,X,LatticeMoments.wienerWeight,pow_zero,one_mul] using hX g N t ht
  let E := ‖((ν * (2 * Real.pi)^2 * (latticeSq k : ℝ) : ℝ) : ℂ)‖
  let D := C d * torusAngularFrequency k
  have hD : 0 ≤ D := mul_nonneg (C_pos d).le (by unfold torusAngularFrequency; positivity)
  let K : ℝ≥0 := ⟨E*A + D*A^2,add_nonneg (mul_nonneg (norm_nonneg _) hA) (mul_nonneg hD (sq_nonneg _))⟩
  refine ⟨K, ?_⟩
  intro N i
  by_cases hk : k ∈ unitModes d N
  · apply (convex_Ici (𝕜 := ℝ) (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => g.equation N t ht k hk i)
    intro t ht
    let v := g.coeff N t
    have hm (p : Mode d) : mass v p ≤ A := (mass_le_cutoff g N ht p).trans (hB N ht)
    have hconv : (∑ p ∈ unitModes d N, mass v p * mass v (k-p)) ≤ A^2 := by
      calc
        _ ≤ ∑ p ∈ unitModes d N, mass v p * A := Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hm _) (mass_nonneg _ _)
        _ = periodicMass N v * A := (Finset.sum_mul ..).symm
        _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (hB N ht) hA
    change ‖periodicGalerkinRhs ν N v k i‖ ≤ E*A + D*A^2
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_left ((component_le_mass v k i).trans (hm k)) (norm_nonneg _)
    · apply (Finset.single_le_sum (fun j _ => norm_nonneg (lerayMode k (transportMode N v k) j)) (Finset.mem_univ i)).trans
      exact (periodic_transport_output_bound N v k (g.solenoidal N t ht)).trans
        (mul_le_mul_of_nonneg_left hconv hD)
  · apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs'
    rw [g.support N t ht k hk i,g.support N s hs' k hk i,dist_self]
    exact mul_nonneg K.property dist_nonneg

theorem periodic_coeff_tendsto (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (k : Mode d) (i : Fin d) :
    Tendsto (fun N => g.coeff N t k i) (cutoffs : Filter ℕ) (𝓝 (coeff g t k i)) := by
  obtain ⟨A,_,hX⟩ := periodic_uniform_all_orders a ha hν hs 0
  apply tendsto_coeff_of_bound g t k i (A := A)
  intro N
  apply ((component_le_mass _ k i).trans (mass_le_cutoff g N ht k)).trans
  simpa only [periodicMass,X,LatticeMoments.wienerWeight,pow_zero,one_mul] using hX g N t ht

/-- All moments of the common cofinal coefficient limit are absolutely
summable and uniformly bounded on the entire forward half-line. -/
theorem periodic_limit_all_orders (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : PeriodicGalerkinTower ν (Physical.coeff a)) (t : ℝ), 0 ≤ t →
      Summable (fun k => LatticeMoments.wienerWeight m k * mass (coeff g t) k) ∧
      (∑' k, LatticeMoments.wienerWeight m k * mass (coeff g t) k) ≤ B := by
  obtain ⟨B,hB,H⟩ := periodic_uniform_all_orders a ha hν hs m
  exact ⟨B,hB,fun g t ht => weighted_tsum_of_limit g ht (periodic_coeff_tendsto ha hν hs g ht) _
    (LatticeMoments.weight_nonneg m) (fun N => H g N t ht)⟩

/-- Each coefficient converges uniformly on compact time windows along
the same cofinal filter for all frequencies, times, and components. -/
theorem periodic_uniform_on_window (ha : Periodic.Admissible a) (hν : 0 < ν)
    (hs : C d * periodicDatumInverseMass a < ν) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (k : Mode d) (i : Fin d) (H : ℝ) :
    TendstoUniformlyOn (fun N t => g.coeff N t k i) (fun t => coeff g t k i)
      (cutoffs : Filter ℕ) (Icc 0 H) := by
  let W := Icc (0 : ℝ) H
  let : CompactSpace W := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → W → ℂ := fun N t => g.coeff N t.val k i
  let f : W → ℂ := fun t => coeff g t.val k i
  obtain ⟨K,hK⟩ := periodic_mode_lipschitz ha hν hs g k
  have he : Equicontinuous F := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (K : ℝ) * r)
    · have h : Tendsto (fun r : ℝ => (K : ℝ) * r) (𝓝 0) (𝓝 ((K : ℝ) * 0)) :=
        Filter.Tendsto.const_mul (K : ℝ) (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))
      simpa only [mul_zero] using h
    · intro x y N
      exact (hK N i).dist_le_mul x.val x.property.1 y.val y.property.1
  have hp : Tendsto F (cutoffs : Filter ℕ) (𝓝 f) :=
    tendsto_pi_nhds.mpr fun x => periodic_coeff_tendsto ha hν hs g x.property.1 k i
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr (UniformFun.tendsto_iff_tendstoUniformly.mp
    ((he.tendsto_uniformFun_iff_pi (cutoffs : Filter ℕ) f).mpr hp))

end Measureman

#print axioms Measureman.periodic_mem_fourierClass
#print axioms Measureman.periodic_mode_lipschitz
#print axioms Measureman.periodic_limit_all_orders
#print axioms Measureman.periodic_uniform_on_window
