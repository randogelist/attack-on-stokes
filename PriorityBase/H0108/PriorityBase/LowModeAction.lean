import ModifiedNSE.InitialEnergy

/-! The contribution of a fixed band of angular frequencies to the integrated
squared Laplacian is paid for by the exact kinetic energy drop of the native
unforced periodic Galerkin solution, uniformly in its cutoff and horizon. -/

namespace PriorityBase.LowModeAction
open ModifiedNSE MeasureTheory Set

noncomputable section

/-- The nonnegative eigenvalue of minus the Laplacian on a unit-torus mode. -/
def eigenvalue {d : ℕ} (k : Mode d) : ℝ :=
  (2 * Real.pi) ^ 2 * (latticeSq k : ℝ)

private theorem eigenvalue_nonneg {d : ℕ} (k : Mode d) : 0 ≤ eigenvalue k := by
  have h : 0 ≤ latticeSq k := Finset.sum_nonneg fun i _ => sq_nonneg (k i)
  exact mul_nonneg (sq_nonneg _) (by exact_mod_cast h)

/-- Squared Laplacian on the active modes with angular frequency at most K
(for K ≥ 0), using normalized unit-torus Fourier coefficients. -/
def lowLaplacianSq {d : ℕ} (K : ℝ) (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, ∑ i : Fin d,
    (if eigenvalue k ≤ K ^ 2 then eigenvalue k ^ 2 else 0) * Complex.normSq (v k i)

theorem lowLaplacianSq_le {d : ℕ} (K : ℝ) (N : ℕ) (v : Coeff d) :
    lowLaplacianSq K N v ≤ K ^ 2 * kineticDissipation N v := by
  unfold lowLaplacianSq kineticDissipation
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro i hi
  change _ ≤ K ^ 2 * (eigenvalue k * Complex.normSq (v k i))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  split_ifs with h
  · simpa only [pow_two] using mul_le_mul_of_nonneg_right h (eigenvalue_nonneg k)
  · exact mul_nonneg (sq_nonneg K) (eigenvalue_nonneg k)

private theorem continuousOn_low {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (K : ℝ) (N : ℕ) :
    ContinuousOn (fun t => lowLaplacianSq K N (g.coeff N t)) (Ici 0) := by
  unfold lowLaplacianSq
  apply continuousOn_finsetSum
  intro k hk
  apply continuousOn_finsetSum
  intro i hi
  have h : ContinuousOn (fun t => g.coeff N t k i) (Ici 0) :=
    fun t ht => (g.equation N t ht k hk i).continuousWithinAt
  exact continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn h)

/-- The energy lost by this individual orbit pays for the low-frequency
part of the integrated action, including at a cutoff below the band edge. -/
theorem low_action_le_energy_drop {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (hν : 0 < ν) (K : ℝ) (N : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, lowLaplacianSq K N (g.coeff N t)) / ν ≤
      K ^ 2 * (kineticEnergy N a - kineticEnergy N (g.coeff N T)) / (2 * ν ^ 2) := by
  let E := fun t => kineticEnergy N (g.coeff N t)
  let D := fun t => kineticDissipation N (g.coeff N t)
  have hc : ContinuousOn E (Icc 0 T) := fun t ht =>
    (g.kineticEnergy_hasDerivWithinAt N ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hd : IntervalIntegrable D volume 0 T :=
    ((g.kineticDissipation_continuousOn N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have deriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : HasDerivAt E ((-2 * ν) * D t) t :=
    (g.kineticEnergy_hasDerivWithinAt N ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have drop := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc deriv (hd.const_mul (-2 * ν))
  rw [intervalIntegral.integral_const_mul] at drop
  have hE : E 0 = kineticEnergy N a := g.kineticEnergy_initial_eq N
  rw [hE] at drop
  have low := intervalIntegral.integral_mono_on hT
    (((continuousOn_low g K N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
    (hd.const_mul (K ^ 2)) (fun t _ => lowLaplacianSq_le K N (g.coeff N t))
  rw [intervalIntegral.integral_const_mul] at low
  change _ ≤ K ^ 2 * (kineticEnergy N a - E T) / (2 * ν ^ 2)
  have drop' : kineticEnergy N a - E T = (2 * ν) * ∫ t in (0 : ℝ)..T, D t := by linarith
  rw [drop']
  calc
    _ ≤ (K ^ 2 * ∫ t in (0 : ℝ)..T, D t) / ν := div_le_div_of_nonneg_right low hν.le
    _ = _ := by field_simp

/-- The same bound in terms of the original physical datum is independent
of both the numerical cutoff and the time horizon. -/
theorem low_action_le {d : ℕ} {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hν : 0 < ν) (K : ℝ) (N : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, lowLaplacianSq K N (g.coeff N t)) / ν ≤
      K ^ 2 * (∫ x, ‖a x‖ ^ 2) / (2 * ν ^ 2) := by
  apply (low_action_le_energy_drop g hν K N hT).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
  exact (sub_le_self _ (kineticEnergy_nonneg N _)).trans (InitialEnergy.kineticEnergy_coeff_le ha N)

/-- The squared Laplacian over the complete active Fourier ball. -/
def laplacianSq {d : ℕ} (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, ∑ i : Fin d, eigenvalue k ^ 2 * Complex.normSq (v k i)

/-- The squared Laplacian restricted to eigenvalues strictly above K². -/
def highLaplacianSq {d : ℕ} (K : ℝ) (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, ∑ i : Fin d,
    (if K ^ 2 < eigenvalue k then eigenvalue k ^ 2 else 0) * Complex.normSq (v k i)

theorem low_add_high {d : ℕ} (K : ℝ) (N : ℕ) (v : Coeff d) :
    lowLaplacianSq K N v + highLaplacianSq K N v = laplacianSq N v := by
  unfold lowLaplacianSq highLaplacianSq laplacianSq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : eigenvalue k ≤ K ^ 2
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- Every part of the total integrated action above the initial-energy bound
must be carried by the Fourier modes strictly above the chosen angular band. -/
theorem total_action_sub_bound_le_high {d : ℕ} {ν : ℝ} {a : Physical.Field d}
    (ha : Periodic.Admissible a) (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (hν : 0 < ν) (K : ℝ) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, laplacianSq N (g.coeff N t)) / ν -
      K ^ 2 * (∫ x, ‖a x‖ ^ 2) / (2 * ν ^ 2) ≤
      (∫ t in (0 : ℝ)..T, highLaplacianSq K N (g.coeff N t)) / ν := by
  have hc : ContinuousOn (fun t => highLaplacianSq K N (g.coeff N t)) (Ici 0) := by
    unfold highLaplacianSq
    apply continuousOn_finsetSum
    intro k hk
    apply continuousOn_finsetSum
    intro i hi
    have h : ContinuousOn (fun t => g.coeff N t k i) (Ici 0) :=
      fun t ht => (g.equation N t ht k hk i).continuousWithinAt
    exact continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn h)
  have hlo : IntervalIntegrable (fun t => lowLaplacianSq K N (g.coeff N t)) volume 0 T :=
    ((continuousOn_low g K N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hhi : IntervalIntegrable (fun t => highLaplacianSq K N (g.coeff N t)) volume 0 T :=
    (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  simp_rw [← low_add_high K N]
  rw [intervalIntegral.integral_add hlo hhi, add_div]
  linarith only [low_action_le ha g hν K N hT]

end
end PriorityBase.LowModeAction
