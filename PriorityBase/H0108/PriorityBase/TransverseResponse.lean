import PriorityBase.TransverseDissipation
import PriorityBase.GalerkinDuhamel

/-! Reconstruction of averaged output coefficients from a transverse slab
of the native Galerkin history and the datum, with a cutoff-uniform error. -/
namespace PriorityBase.TransverseResponse
open ModifiedNSE MeasureTheory Set TransverseStress TransverseDissipation GalerkinDuhamel
noncomputable section
variable {d : ℕ}

private theorem kept_transport (c : Fin d) (m : ℝ) (N : ℕ) (v : Coeff d) (k : Mode d)
    (hk : k c = 0) : transport ((unitModes d N) \ highModes c m N) v k =
      transportMode N (slab c m v) k := by
  funext i
  have split := Finset.sum_sdiff (s₁ := highModes c m N) (s₂ := unitModes d N)
    (f := fun r => (∑ j, v r j * ((k j-r j : ℤ) : ℂ)) *
      ((2*Real.pi : ℝ) : ℂ) * Complex.I * v (k-r) i) (Finset.filter_subset _ _)
  change transport _ v k i + highTransport c m N v k i = transportMode N v k i at split
  rw [highTransport_eq_sub_slab c m N v k i hk] at split
  linear_combination split

/-- Duhamel prediction using both velocity factors from the observed slab. -/
def fromSlab {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (c : Fin d)
    (m : ℝ) (N : ℕ) (T : ℝ) (k : Mode d) (i : Fin d) : ℂ :=
  weight ν T k 0 * a k i - ∫ t in (0:ℝ)..T, weight ν T k t *
    lerayMode k (transportMode N (slab c m (g.coeff N t)) k) i

theorem error_eq_neg_response {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (c : Fin d) (m : ℝ) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) {k : Mode d}
    (active : k ∈ unitModes d N) (hk : k c = 0) (i : Fin d) :
    g.coeff N T k i - fromSlab g c m N T k i = -response g N (highModes c m N) T k i := by
  have sub : highModes c m N ⊆ unitModes d N := Finset.filter_subset _ _
  have split := response_union g N (Finset.sdiff_disjoint (t := unitModes d N)
    (s := highModes c m N)) hT k i
  rw [Finset.sdiff_union_of_subset sub] at split
  have eq := coeff_add_response g N hT active i
  rw [split] at eq
  have low : weight ν T k 0 * a k i - fromSlab g c m N T k i =
      response g N ((unitModes d N) \ highModes c m N) T k i := by
    unfold fromSlab response
    simp_rw [kept_transport c m N _ k hk]
    abel
  linear_combination eq + low

/-- The measured source energy drop supplies an error bound on the predicted
averaged coefficient, uniformly in the Galerkin cutoff and observation time. -/
theorem reconstruction_le_drop {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (hν : 0 < ν) (c : Fin d) {m : ℝ} (hm : 0 < m) (N : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {k : Mode d} (active : k ∈ unitModes d N) (hk : k c = 0) (i : Fin d) :
    ‖g.coeff N T k i - fromSlab g c m N T k i‖ ≤
      (((d:ℝ)+1) * (2*Real.pi * Real.sqrt (latticeSq k : ℝ))) *
      ((kineticEnergy N a - kineticEnergy N (g.coeff N T)) / (2*ν*(2*Real.pi*m)^2)) := by
  let C := ((d:ℝ)+1) * (2*Real.pi * Real.sqrt (latticeSq k : ℝ))
  have Cpos : 0 ≤ C := by dsimp [C]; positivity
  have hI : IntervalIntegrable (fun t => C * highEnergy c m N (g.coeff N t)) volume 0 T :=
    (((highEnergy_continuousOn g c m N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT).const_mul C
  rw [error_eq_neg_response g c m N hT active hk i, norm_neg]
  unfold response
  calc
    _ ≤ ∫ t in (0:ℝ)..T, C * highEnergy c m N (g.coeff N t) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hT _ hI
      filter_upwards with t ht
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one hν.le ht.2 k)).trans
        (tower_projected_highTransport_le g c m N ht.1.le k i hk)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (highEnergy_integral_le_drop g hν c hm N hT) Cpos

/-- Using the physical datum instead of the observed energy drop gives a
uniform m⁻² estimate over all horizons and active native cutoffs. -/
theorem reconstruction_le {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hν : 0 < ν) (c : Fin d) {m : ℝ}
    (hm : 0 < m) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) {k : Mode d}
    (active : k ∈ unitModes d N) (hk : k c = 0) (i : Fin d) :
    ‖g.coeff N T k i - fromSlab g c m N T k i‖ ≤
      (((d:ℝ)+1) * (2*Real.pi * Real.sqrt (latticeSq k : ℝ))) *
      ((∫ x, ‖a x‖^2) / (2*ν*(2*Real.pi*m)^2)) := by
  apply (reconstruction_le_drop g hν c hm N hT active hk i).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right ((sub_le_self _ (kineticEnergy_nonneg _ _)).trans
    (InitialEnergy.kineticEnergy_coeff_le ha N)) (by positivity)

end
end PriorityBase.TransverseResponse
