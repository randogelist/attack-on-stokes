import PriorityBase.TransverseStress
import ModifiedNSE.InitialEnergy
import ModifiedNSE.FourierEvolutionLimit

/-! Dissipation of a transverse Fourier tail on the unit torus. -/
namespace PriorityBase.TransverseDissipation

open ModifiedNSE PriorityBase.TransverseStress MeasureTheory Set
noncomputable section

/-- The selected cyclic frequency alone supplies the Laplacian lower bound,
uniformly over every horizontal frequency and every velocity component. -/
theorem transverse_poincare {d : ℕ} (c : Fin d) {m : ℝ} (hm : 0 ≤ m)
    (N : ℕ) (v : Coeff d) :
    (2 * Real.pi * m)^2 * highEnergy c m N v ≤ kineticDissipation N v := by
  let w (k : Mode d) := (2 * Real.pi)^2 * (latticeSq k : ℝ)
  have coord (k : Mode d) : (k c : ℝ)^2 ≤ (latticeSq k : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := fun j : Fin d => k j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ c))
  have weight (k) (hk : k ∈ highModes c m N) : (2 * Real.pi * m)^2 ≤ w k := by
    have hc := (Finset.mem_filter.mp hk).2
    have sq := pow_le_pow_left₀ hm hc 2
    rw [sq_abs] at sq
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq.trans (coord k)) (sq_nonneg _)
  unfold highEnergy
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ highModes c m N, ∑ i : Fin d, w k * Complex.normSq (v k i) := by
      exact Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (weight k hk) (Complex.normSq_nonneg _)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro k _ _
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (coord k))) (Complex.normSq_nonneg _)

/-- Continuity of the tail observable follows from the native finite coefficient ODE. -/
theorem highEnergy_continuousOn {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (c : Fin d) (m : ℝ) (N : ℕ) :
    ContinuousOn (fun t => highEnergy c m N (g.coeff N t)) (Ici 0) := by
  apply continuousOn_finsetSum
  intro k hk
  apply continuousOn_finsetSum
  intro i _
  exact Complex.continuous_normSq.comp_continuousOn' (fun t ht =>
    (g.equation N t ht k (Finset.mem_filter.mp hk).1 i).continuousWithinAt)

/-- The time integral of the tail is paid for by the actual energy loss of
this cutoff's orbit. The unit-torus physical angular threshold is 2πm. -/
theorem highEnergy_integral_le_drop {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (hν : 0 < ν) (c : Fin d)
    {m : ℝ} (hm : 0 < m) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, highEnergy c m N (g.coeff N t)) ≤
      (kineticEnergy N a - kineticEnergy N (g.coeff N T)) / (2 * ν * (2 * Real.pi * m)^2) := by
  let E := fun t => kineticEnergy N (g.coeff N t)
  let D := fun t => kineticDissipation N (g.coeff N t)
  have hc : ContinuousOn E (Icc 0 T) := fun t ht =>
    (g.kineticEnergy_hasDerivWithinAt N ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hD : IntervalIntegrable D volume 0 T :=
    ((g.kineticDissipation_continuousOn N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have deriv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : HasDerivAt E ((-2 * ν) * D t) t :=
    (g.kineticEnergy_hasDerivWithinAt N ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have drop := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc deriv (hD.const_mul (-2 * ν))
  rw [intervalIntegral.integral_const_mul, show E 0 = _ from g.kineticEnergy_initial_eq N] at drop
  have integrable : IntervalIntegrable (fun t => highEnergy c m N (g.coeff N t)) volume 0 T :=
    ((highEnergy_continuousOn g c m N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have tail := intervalIntegral.integral_mono_on hT (integrable.const_mul ((2*Real.pi*m)^2)) hD
    (fun t _ => transverse_poincare c hm.le N (g.coeff N t))
  rw [intervalIntegral.integral_const_mul] at tail
  apply (le_div_iff₀ (by positivity)).mpr
  change _ ≤ kineticEnergy N a - E T
  have eq : kineticEnergy N a - E T = (2 * ν) * ∫ t in (0:ℝ)..T, D t := by linarith
  rw [eq]
  calc
    _ = (2*ν) * ((2*Real.pi*m)^2 * ∫ t in (0:ℝ)..T, highEnergy c m N (g.coeff N t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left tail (by positivity)

/-- The same O(m⁻²) bound for all Galerkin cutoffs N and all horizons T ≥ 0,
in terms of the squared kinetic norm of the original physical datum. -/
theorem highEnergy_integral_le {d : ℕ} {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hν : 0 < ν) (c : Fin d)
    {m : ℝ} (hm : 0 < m) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, highEnergy c m N (g.coeff N t)) ≤
      (∫ x, ‖a x‖^2) / (2 * ν * (2 * Real.pi * m)^2) := by
  apply (highEnergy_integral_le_drop g hν c hm N hT).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sub_le_self _ (kineticEnergy_nonneg _ _)).trans (InitialEnergy.kineticEnergy_coeff_le ha N)

/-- Squared Fourier weight for the inhomogeneous negative Sobolev norm of
order (d+3)/2. Here the equivalent lattice 1-norm is used in the weight. -/
def weakNorm {d : ℕ} (S : Finset (Mode d)) (f : Coeff d) : ℝ :=
  Real.sqrt (∑ k ∈ S, (LatticeMoments.wienerWeight (d+3) k)⁻¹ *
    ∑ i : Fin d, ‖f k i‖ ^ 2)

/-- A fixed constant, independent of the output set, the cutoff and time. -/
def weakConstant (d : ℕ) : ℝ := Real.sqrt ((d : ℝ) *
  ∑' k : Mode d, (LatticeMoments.wienerWeight (d+1) k)⁻¹)

private theorem weight_loss {d : ℕ} (k : Mode d) :
    (LatticeMoments.wienerWeight (d+3) k)⁻¹ * (Real.sqrt (latticeSq k : ℝ))^2 ≤
      (LatticeMoments.wienerWeight (d+1) k)⁻¹ := by
  let r := ∑ j : Fin d, |(k j : ℝ)|
  have hr : 0 ≤ r := Finset.sum_nonneg fun j _ => abs_nonneg _
  have sr : Real.sqrt (latticeSq k : ℝ) ≤ r := by
    apply (Real.sqrt_le_left hr).mpr
    dsimp only [r, latticeSq]
    push_cast
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun j : Fin d => |(k j : ℝ)|) (fun j _ => abs_nonneg _)
  have estim := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sr.trans (show r ≤ 1+r by linarith)) 2
  change ((1+r)^(d+3))⁻¹ * _ ≤ ((1+r)^(d+1))⁻¹
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), show d+3 = (d+1)+2 by omega, pow_add _ (d+1) 2,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact estim

/-- Summing all coordinates and any finite family of output modes costs just
one constant when a Fourier force has a pointwise first-order envelope. -/
theorem weakNorm_le {d : ℕ} (S : Finset (Mode d)) (f : Coeff d) {A : ℝ} (hA : 0 ≤ A)
    (bounds : ∀ k ∈ S, ∀ i, ‖f k i‖ ≤ A * Real.sqrt (latticeSq k : ℝ)) :
    weakNorm S f ≤ weakConstant d * A := by
  let w (k : Mode d) := (LatticeMoments.wienerWeight (d+1) k)⁻¹
  have hw (k : Mode d) : 0 ≤ w k := inv_nonneg.mpr (LatticeMoments.weight_nonneg _ _)
  have sw : Summable w := FourierEvolutionLimit.inverse_weight_summable d
  have partialSum : (∑ k ∈ S, w k) ≤ ∑' k, w k := sw.sum_le_tsum S (fun k _ => hw k)
  have nonneg : 0 ≤ (d:ℝ) * ∑' k, w k := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hw)
  change Real.sqrt _ ≤ Real.sqrt ((d:ℝ) * ∑' k, w k) * A
  rw [← Real.sqrt_sq hA, ← Real.sqrt_mul nonneg]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ k ∈ S, (d:ℝ) * A^2 * w k := by
      apply Finset.sum_le_sum
      intro k hk
      let g := Real.sqrt (latticeSq k : ℝ)
      let v := (LatticeMoments.wienerWeight (d+3) k)⁻¹
      have hv : 0 ≤ v := inv_nonneg.mpr (LatticeMoments.weight_nonneg _ _)
      calc
        _ ≤ v * (∑ _i : Fin d, (A*g)^2) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (bounds k hk i) _) hv
        _ = (d:ℝ) * A^2 * (v * g^2) := by simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (weight_loss k) (by positivity)
    _ = (d:ℝ) * A^2 * ∑ k ∈ S, w k := (Finset.mul_sum ..).symm
    _ ≤ _ := by calc
      _ ≤ (d:ℝ) * A^2 * ∑' k, w k := mul_le_mul_of_nonneg_left partialSum (by positivity)
      _ = _ := by ring

/-- Negative Sobolev norm of the transverse contribution to the projected
transport at every averaged output in S, including arbitrary horizontal modes. -/
def projectedTailNorm {d : ℕ} (S : Finset (Mode d)) (c : Fin d) (m : ℝ) (N : ℕ)
    (v : Coeff d) : ℝ :=
  weakNorm (S.filter fun k => k c = 0) (fun k => lerayMode k (highTransport c m N v k))

private theorem norm_le_energy {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (S : Finset (Mode d)) (c : Fin d) (m : ℝ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    projectedTailNorm S c m N (g.coeff N t) ≤
      (weakConstant d * (((d:ℝ)+1) * (2*Real.pi))) * highEnergy c m N (g.coeff N t) := by
  let E := highEnergy c m N (g.coeff N t)
  have he : 0 ≤ E := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [mul_assoc]
  apply weakNorm_le _ _ (by change 0 ≤ _ * E; positivity)
  intro k hk i
  calc
    _ ≤ _ := tower_projected_highTransport_le g c m N ht k i (Finset.mem_filter.mp hk).2
    _ = _ := by ring

private theorem projectedTailNorm_continuousOn {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (S : Finset (Mode d)) (c : Fin d) (m : ℝ) (N : ℕ) :
    ContinuousOn (fun t => projectedTailNorm S c m N (g.coeff N t)) (Ici 0) := by
  have v (k i) : ContinuousOn (fun t => g.coeff N t k i) (Ici 0) := by
    by_cases hk : k ∈ unitModes d N
    · exact fun t ht => (g.equation N t ht k hk i).continuousWithinAt
    · exact continuousOn_const.congr (fun t ht => g.support N t ht k hk i)
  have h (k i) : ContinuousOn (fun t => highTransport c m N (g.coeff N t) k i) (Ici 0) := by
    apply continuousOn_finsetSum
    intro r _
    exact (((continuousOn_finsetSum _ (fun j _ => (v r j).mul continuousOn_const)).mul
      continuousOn_const).mul continuousOn_const).mul (v (k-r) i)
  have l (k i) : ContinuousOn
      (fun t => lerayMode k (highTransport c m N (g.coeff N t) k) i) (Ici 0) := by
    unfold lerayMode
    split_ifs
    · exact continuousOn_const
    · apply (h k i).sub
      exact (continuousOn_const.mul (continuousOn_finsetSum _ (fun j _ =>
        continuousOn_const.mul (h k j)))).div_const _
  apply Real.continuous_sqrt.comp_continuousOn'
  apply continuousOn_finsetSum
  intro k _
  exact continuousOn_const.mul (continuousOn_finsetSum _ (fun i _ => (l k i).norm.pow 2))

/-- Uniform L¹-time H^(-(d+3)/2) bound for the full projected force from
the transverse tail on the averaged modes. The finite output set S is
arbitrary and can in particular include every active Galerkin output. -/
theorem projectedTailNorm_integral_le {d : ℕ} {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hν : 0 < ν)
    (S : Finset (Mode d)) (c : Fin d) {m : ℝ} (hm : 0 < m) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, projectedTailNorm S c m N (g.coeff N t)) ≤
      (weakConstant d * (((d:ℝ)+1) * (2*Real.pi))) *
        ((∫ x, ‖a x‖^2) / (2 * ν * (2 * Real.pi * m)^2)) := by
  let C := weakConstant d * (((d:ℝ)+1) * (2*Real.pi))
  have C0 : 0 ≤ C := by dsimp [C, weakConstant]; positivity
  have energy : IntervalIntegrable (fun t => highEnergy c m N (g.coeff N t)) volume 0 T :=
    ((highEnergy_continuousOn g c m N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have obs : IntervalIntegrable (fun t => projectedTailNorm S c m N (g.coeff N t)) volume 0 T :=
    ((projectedTailNorm_continuousOn g S c m N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have est := intervalIntegral.integral_mono_on hT obs (energy.const_mul C)
    (fun t ht => norm_le_energy g S c m N ht.1)
  rw [intervalIntegral.integral_const_mul] at est
  exact est.trans (mul_le_mul_of_nonneg_left (highEnergy_integral_le ha g hν c hm N hT) C0)

/-- The untruncated norm includes every integer output in the averaged plane,
even when the two participating input frequencies sum outside the active ball. -/
def fullProjectedTailNorm {d : ℕ} (c : Fin d) (m : ℝ) (N : ℕ) (v : Coeff d) : ℝ :=
  Real.sqrt (∑' k : Mode d, if k c = 0 then (LatticeMoments.wienerWeight (d+3) k)⁻¹ *
    (∑ i : Fin d, ‖lerayMode k (highTransport c m N v k) i‖ ^ 2) else 0)

private def outputSet (d N : ℕ) : Finset (Mode d) :=
  ((unitModes d N) ×ˢ (unitModes d N)).image (fun z => z.1 + z.2)

private theorem full_eq_finite {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (c : Fin d) (m : ℝ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    fullProjectedTailNorm c m N (g.coeff N t) =
      projectedTailNorm (outputSet d N) c m N (g.coeff N t) := by
  have off (k : Mode d) (hk : k ∉ outputSet d N) (i : Fin d) :
      highTransport c m N (g.coeff N t) k i = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have outside : k-r ∉ unitModes d N := by
      intro hq
      apply hk
      apply Finset.mem_image.mpr
      exact ⟨(r,k-r), Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr).1,hq⟩, add_sub_cancel _ _⟩
    rw [g.support N t ht (k-r) outside i, mul_zero]
  unfold fullProjectedTailNorm projectedTailNorm weakNorm
  rw [tsum_eq_sum (s := outputSet d N), Finset.sum_filter]
  intro k hk
  by_cases h0 : k = 0 <;> simp [lerayMode, off k hk, h0]

/-- Full Fourier-series form of the native projected-force bound. -/
theorem fullProjectedTailNorm_integral_le {d : ℕ} {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hν : 0 < ν)
    (c : Fin d) {m : ℝ} (hm : 0 < m) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, fullProjectedTailNorm c m N (g.coeff N t)) ≤
      (weakConstant d * (((d:ℝ)+1) * (2*Real.pi))) *
        ((∫ x, ‖a x‖^2) / (2 * ν * (2 * Real.pi * m)^2)) := by
  have eq := intervalIntegral.integral_congr (μ := volume) (a := (0:ℝ)) (b := T) (fun t ht =>
    full_eq_finite g c m N (t := t) ((show t ∈ Icc 0 T by simpa [uIcc_of_le hT] using ht).1))
  exact eq.trans_le (projectedTailNorm_integral_le ha g hν _ c hm N hT)

end
end PriorityBase.TransverseDissipation
