import MeasuremanContinuation
import ModifiedNSE.WienerConvolution
import ModifiedNSE.LatticeMoments

open ModifiedNSE ModifiedNSE.Wiener MeasureTheory Set
open scoped ENNReal Topology

namespace Measureman

noncomputable def torusAngularFrequency {d : ℕ} (k : Mode d) : ℝ :=
  (2 * Real.pi) * Real.sqrt (latticeSq k : ℝ)

private theorem torusAngularFrequency_nonneg {d : ℕ} (k : Mode d) : 0 ≤ torusAngularFrequency k := by
  unfold torusAngularFrequency
  positivity

private theorem component_le_radial_frequency {d : ℕ} (k : Mode d) (i : Fin d) :
    ‖(k i : ℂ)‖ ≤ Real.sqrt (latticeSq k : ℝ) := by
  have H : (k i)^2 ≤ latticeSq k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  rw [← Complex.ofReal_intCast, Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_le_sqrt (by exact_mod_cast H)

/-- Solenoidality moves the derivative in the finite periodic transport to
the output mode, uniformly in the Galerkin cutoff. -/
theorem periodic_transport_output_bound {d : ℕ} (N : ℕ) (v : Coeff d) (k : Mode d)
    (hdiv : ∀ p : Mode d, ∑ j : Fin d, (p j : ℂ) * v p j = 0) :
    (∑ i, ‖lerayMode k (transportMode N v k) i‖) ≤
      C d * torusAngularFrequency k * ∑ p ∈ unitModes d N, mass v p * mass v (k-p) := by
  have dot (p : Mode d) : (∑ j, v p j * ((k j - p j : ℤ) : ℂ)) = ∑ j, (k j : ℂ) * v p j := by
    simp_rw [Int.cast_sub, mul_comm (v p _) _,sub_mul,Finset.sum_sub_distrib,hdiv,sub_zero]
  have hdot (p : Mode d) : ‖∑ j, (k j : ℂ) * v p j‖ ≤ Real.sqrt (latticeSq k : ℝ) * mass v p := by
    apply (norm_sum_le _ _).trans
    rw [mass,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (component_le_radial_frequency k i) (norm_nonneg _))
  have htwo : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hterm (p : Mode d) (i : Fin d) :
      ‖(∑ j, v p j * ((k j - p j : ℤ) : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I * v (k-p) i‖ ≤
      torusAngularFrequency k * mass v p * ‖v (k-p) i‖ := by
    rw [dot]
    simp only [norm_mul,htwo,Complex.norm_I,mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right (hdot p) (by positivity : 0 ≤ 2*Real.pi)).trans_eq (by unfold torusAngularFrequency; ring)
  have ht : (∑ i, ‖transportMode N v k i‖) ≤ torusAngularFrequency k *
        ∑ p ∈ unitModes d N, mass v p * mass v (k-p) := by
    calc
      _ ≤ ∑ i, ∑ p ∈ unitModes d N, torusAngularFrequency k * mass v p * ‖v (k-p) i‖ :=
        Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hterm p i)
      _ = _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.mul_sum, mul_assoc]
        rfl
  exact (leray_mass_le k (transportMode N v k)).trans
    ((mul_le_mul_of_nonneg_left ht (C_pos d).le).trans_eq (mul_assoc _ _ _).symm)

/-- Multiply each coefficient by a scalar mode weight. -/
noncomputable def periodicWeightedCoeffs {d : ℕ} (w : Mode d → ℝ) (v : Coeff d) : Coeff d :=
  fun k i => (w k : ℂ) * v k i

private theorem weighted_one {d : ℕ} (v : Coeff d) :
    periodicWeightedCoeffs (fun _ => 1) v = v := by
  funext k i
  simp [periodicWeightedCoeffs]

private theorem weighted_norm {d : ℕ} (w : Mode d → ℝ) (hw : ∀ k, 0 ≤ w k) (v : Coeff d) (k : Mode d) (i : Fin d) :
    ‖periodicWeightedCoeffs w v k i‖ = w k * ‖v k i‖ := by
  simp only [periodicWeightedCoeffs,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw k)]

private theorem weighted_mass {d : ℕ} (w : Mode d → ℝ) (hw : ∀ k, 0 ≤ w k) (v : Coeff d) (k : Mode d) :
    mass (periodicWeightedCoeffs w v) k = w k * mass v k := by
  simp only [mass,periodicWeightedCoeffs,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw k),Finset.mul_sum]

/-- Submultiplicative weights preserve the constant in the inverse-frequency
forcing estimate. This allows different weights for different moment orders. -/
theorem periodic_weighted_inverse_forcing {d : ℕ} (N : ℕ) (v : Coeff d)
    (w : Mode d → ℝ) (hw : ∀ k, 0 ≤ w k) (hadd : ∀ p q, w (p+q) ≤ w p * w q)
    (hdiv : ∀ p : Mode d, ∑ j : Fin d, (p j : ℂ) * v p j = 0)
    (hs : ∀ k ∉ unitModes d N, ∀ i, v k i = 0) :
    (∑ k ∈ unitModes d N, (torusAngularFrequency k)⁻¹ *
      (w k * ∑ i, ‖lerayMode k (transportMode N v k) i‖)) ≤
      C d * (∑ k ∈ unitModes d N, mass (periodicWeightedCoeffs w v) k)^2 := by
  classical
  let S := unitModes d N
  let z := periodicWeightedCoeffs w v
  have hconv (k : Mode d) : w k * (∑ p ∈ S, mass v p * mass v (k-p)) ≤
      ∑ p ∈ S, mass z p * mass z (k-p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have h := hadd p (k-p)
    rw [add_sub_cancel] at h
    simpa only [z,weighted_mass w hw,mul_mul_mul_comm] using
      (mul_le_mul_of_nonneg_right h (mul_nonneg (mass_nonneg v p) (mass_nonneg v (k-p))))
  have hk (k : Mode d) : (torusAngularFrequency k)⁻¹ * (w k * ∑ i, ‖lerayMode k (transportMode N v k) i‖) ≤
      C d * ∑ p ∈ S, mass z p * mass z (k-p) := by
    by_cases h : torusAngularFrequency k = 0
    · simp only [h,inv_zero,zero_mul]
      exact mul_nonneg (C_pos d).le (Finset.sum_nonneg fun p _ => mul_nonneg (mass_nonneg z p) (mass_nonneg z _))
    apply le_trans _ (mul_le_mul_of_nonneg_left (hconv k) (C_pos d).le)
    have H := mul_le_mul_of_nonneg_left (periodic_transport_output_bound N v k hdiv) (mul_nonneg (inv_nonneg.mpr (torusAngularFrequency_nonneg k)) (hw k))
    calc
      _ = ((torusAngularFrequency k)⁻¹ * w k) * _ := (mul_assoc _ _ _).symm
      _ ≤ _ := H
      _ = _ := by dsimp [S]; field_simp
  have hshift (p : Mode d) : (∑ k ∈ S, mass z (k-p)) ≤ ∑ q ∈ S, mass z q := by
    let Q := S.image (fun k => k-p)
    have hQ : (∑ q ∈ Q, mass z q) = ∑ k ∈ S, mass z (k-p) :=
      Finset.sum_image fun _ _ _ _ h => sub_left_inj.mp h
    rw [← hQ]
    calc
      _ ≤ ∑ q ∈ Q ∪ S, mass z q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun q _ _ => mass_nonneg z q)
      _ = _ := Finset.sum_subset Finset.subset_union_right (fun q _ hq => by simp [z,periodicWeightedCoeffs,mass,hs q hq]) |>.symm
  apply (Finset.sum_le_sum fun k _ => hk k).trans
  rw [← Finset.mul_sum, pow_two]
  apply mul_le_mul_of_nonneg_left _ (C_pos d).le
  rw [Finset.sum_comm,Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hshift p) (mass_nonneg z p)

/-- The summed inverse-frequency forcing is bounded by the square of the
unweighted Fourier mass on every native periodic Galerkin slice. -/
theorem periodic_inverse_forcing_bound {d : ℕ} (N : ℕ) (v : Coeff d)
    (hdiv : ∀ p : Mode d, ∑ j : Fin d, (p j : ℂ) * v p j = 0)
    (hs : ∀ k ∉ unitModes d N, ∀ i, v k i = 0) :
    (∑ k ∈ unitModes d N, (torusAngularFrequency k)⁻¹ *
      ∑ i, ‖lerayMode k (transportMode N v k) i‖) ≤ C d * (∑ k ∈ unitModes d N, mass v k)^2 := by
  simpa only [one_mul,weighted_mass (fun _ => 1) (fun _ => zero_le_one)] using
    periodic_weighted_inverse_forcing N v (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ => by simp) hdiv hs

private theorem angularFrequency_pos_of_mem {d N : ℕ} {k : Mode d} (hk : k ∈ unitModes d N) :
    0 < torusAngularFrequency k := by
  have hn : k ≠ 0 := (Finset.mem_filter.mp hk).2.1
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hc : 0 < ‖(k i : ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hi)
  exact mul_pos (by positivity) (hc.trans_le (component_le_radial_frequency k i))

/-- The unweighted Fourier mass on the native cutoff interpolates between
inverse-frequency mass and the first dissipative moment. -/
theorem periodic_mass_interpolation {d : ℕ} (N : ℕ) (v : Coeff d) :
    (∑ k ∈ unitModes d N, mass v k)^2 ≤
      (∑ k ∈ unitModes d N, (torusAngularFrequency k)⁻¹ * mass v k) *
        ∑ k ∈ unitModes d N, torusAngularFrequency k * mass v k := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun k _ => mul_nonneg (inv_nonneg.mpr (torusAngularFrequency_nonneg k)) (mass_nonneg v k))
    (fun k _ => mul_nonneg (torusAngularFrequency_nonneg k) (mass_nonneg v k))
  intro k hk
  apply le_of_eq
  field_simp [(angularFrequency_pos_of_mem hk).ne']

/-- Native Galerkin towers satisfy the inverse-mass nonlinear bound on
each nonnegative-time slice at every dimension and cutoff. -/
theorem periodic_tower_inverse_forcing {d : ℕ} {ν : ℝ} {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ k ∈ unitModes d N, (torusAngularFrequency k)⁻¹ *
      ∑ i, ‖lerayMode k (transportMode N (g.coeff N t) k) i‖) ≤
      C d * (∑ k ∈ unitModes d N, mass (g.coeff N t) k)^2 :=
  periodic_inverse_forcing_bound N (g.coeff N t) (g.solenoidal N t ht) (g.support N t ht)

private theorem integrated_heat_mode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (u F : ℝ → E) (hu : Continuous u) (hF : Continuous F)
    {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (he : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (F s - q • u s) s) :
    ‖u t‖ + q * (∫ s in 0..t, ‖u s‖) ≤ ‖u 0‖ + ∫ s in 0..t, ‖F s‖ := by
  have H := heatMode_dissipation_of_ode hq ht hu.continuousOn hF.continuousOn hF.measurable he
  have hInt (g : ℝ → ℝ) (hg : Continuous g) (hn : ∀ s, 0 ≤ g s) :
      (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (g s)) = ENNReal.ofReal (∫ s in 0..t, g s) := by
    rw [intervalIntegral.integral_of_le ht]
    exact (ofReal_integral_eq_lintegral_ofReal ((hg.intervalIntegrable 0 t).1) (Filter.Eventually.of_forall hn)).symm
  simp only [← ENNReal.ofReal_mul hq, hInt (fun s => q * ‖u s‖) (continuous_const.mul hu.norm) (fun s => mul_nonneg hq (norm_nonneg _)),
    hInt _ hF.norm (fun s => norm_nonneg _),intervalIntegral.integral_const_mul,
    ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hq (intervalIntegral.integral_nonneg ht (fun s _ => norm_nonneg _))),
    ← ENNReal.ofReal_add (norm_nonneg _) (intervalIntegral.integral_nonneg ht (fun s _ => norm_nonneg _))] at H
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg ht (fun s _ => norm_nonneg _)))).mp H

private theorem tower_coeff_continuous {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) (k : Mode d) (i : Fin d) : Continuous (fun t : ℝ => g.coeff N (max t 0) k i) := by
  have hc : ContinuousOn (fun s => g.coeff N s k i) (Set.Ici 0) := by
    by_cases hk : k ∈ unitModes d N
    · exact fun t ht => (g.equation N t ht k hk i).continuousWithinAt
    · exact continuousOn_const.congr (fun t ht => g.support N t ht k hk i)
  exact hc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)

private theorem projected_transport_continuous {d : ℕ} {v : ℝ → Coeff d}
    (h : ∀ k i, Continuous (fun t => v t k i)) (N : ℕ) (k : Mode d) (i : Fin d) :
    Continuous (fun t => lerayMode k (transportMode N (v t) k) i) := by
  classical
  by_cases hk : k = 0
  · simp only [lerayMode,if_pos hk,Pi.zero_apply]
    exact continuous_const
  · simp only [lerayMode,if_neg hk,transportMode]
    apply Continuous.sub
    · fun_prop (disch := assumption)
    · apply Continuous.div_const
      fun_prop (disch := assumption)

private theorem torusAngularFrequency_sq {d : ℕ} (k : Mode d) :
    (torusAngularFrequency k)^2 = (2 * Real.pi)^2 * (latticeSq k : ℝ) := by
  have hn : (0 : ℤ) ≤ latticeSq k := Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  rw [torusAngularFrequency,mul_pow,Real.sq_sqrt (by exact_mod_cast hn)]

/-- Integrated viscous dissipation for one native Galerkin coefficient,
including cutoffs and initial time zero. -/
theorem periodic_mode_dissipation {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (N : ℕ) {k : Mode d} (hk : k ∈ unitModes d N)
    (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    ‖g.coeff N t k i‖ + ν * (torusAngularFrequency k)^2 * (∫ s in 0..t, ‖g.coeff N s k i‖) ≤
      ‖g.coeff N 0 k i‖ + ∫ s in 0..t, ‖lerayMode k (transportMode N (g.coeff N s) k) i‖ := by
  let v (s : ℝ) := g.coeff N (max s 0)
  let F (s : ℝ) := -lerayMode k (transportMode N (v s) k) i
  have hF : Continuous F := (projected_transport_continuous (tower_coeff_continuous g N) N k i).neg
  let q := ν * (torusAngularFrequency k)^2
  have he (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : HasDerivAt (fun r => v r k i) (F s - q • v s k i) s := by
    have H := (g.equation N s hs.1.le k hk i).hasDerivAt (Ici_mem_nhds hs.1)
    have hval : periodicGalerkinRhs ν N (g.coeff N s) k i = F s - q • v s k i := by
      simp only [periodicGalerkinRhs,F,v,max_eq_left hs.1.le,q,torusAngularFrequency_sq,Complex.real_smul,
        Complex.ofReal_mul,Complex.ofReal_pow]
      ring
    rw [hval] at H
    exact H.congr_of_eventuallyEq ((lt_mem_nhds hs.1).mono fun r hr => by simp [v,max_eq_left hr.le])
  have H := integrated_heat_mode (fun s => v s k i) F (tower_coeff_continuous g N k i) hF
    (mul_nonneg hν (sq_nonneg _)) ht he
  have hI : (∫ s in 0..t, ‖v s k i‖) = ∫ s in 0..t, ‖g.coeff N s k i‖ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp [v,max_eq_left hs.1]
  have hJ : (∫ s in 0..t, ‖F s‖) = ∫ s in 0..t, ‖lerayMode k (transportMode N (g.coeff N s) k) i‖ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp [F,v,max_eq_left hs.1]
  simpa only [hI,hJ,v,max_eq_left ht,max_self] using H

private theorem integral_modes {d : ℕ} (S : Finset (Mode d)) {t : ℝ} (ht : 0 ≤ t)
    (w : Mode d → ℝ) (f : Mode d → Fin d → ℝ → ℝ)
    (hf : ∀ k i, ContinuousOn (f k i) (Icc 0 t)) :
    (∫ s in 0..t, ∑ k ∈ S, w k * ∑ i, f k i s) =
      ∑ k ∈ S, w k * ∑ i, ∫ s in 0..t, f k i s := by
  have hi {g : ℝ → ℝ} (h : ContinuousOn g (Icc 0 t)) : IntervalIntegrable g volume 0 t :=
    (uIcc_of_le ht ▸ h : ContinuousOn g (uIcc 0 t)).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun i _ => hi (hf k i))]
  · exact fun k _ => hi (continuousOn_const.mul (continuousOn_finsetSum _ (fun i _ => hf k i)))

noncomputable def periodicInverseMass {d : ℕ} (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, (torusAngularFrequency k)⁻¹ * mass v k

noncomputable def periodicMass {d : ℕ} (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, mass v k

noncomputable def periodicDissipation {d : ℕ} (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, torusAngularFrequency k * mass v k

private theorem tower_slice_continuousOn {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) (k : Mode d) (i : Fin d) {t : ℝ} : ContinuousOn (fun s => g.coeff N s k i) (Icc 0 t) :=
  (tower_coeff_continuous g N k i).continuousOn.congr fun s hs => by simp only [max_eq_left hs.1]

private theorem tower_forcing_continuousOn {d : ℕ} {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (N : ℕ) (k : Mode d) (i : Fin d) {t : ℝ} :
    ContinuousOn (fun s => lerayMode k (transportMode N (g.coeff N s) k) i) (Icc 0 t) :=
  (projected_transport_continuous (tower_coeff_continuous g N) N k i).continuousOn.congr
    fun s hs => by simp only [max_eq_left hs.1]

set_option maxHeartbeats 600000 in
/-- Summing the weighted mode equations gives the inverse-mass dissipation estimate. -/
theorem periodic_weighted_inverse_mass_energy {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (N : ℕ)
    (w : Mode d → ℝ) (hw : ∀ k, 0 ≤ w k) (hadd : ∀ p q, w (p+q) ≤ w p * w q) {t : ℝ} (ht : 0 ≤ t) :
    periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N t)) + ν * (∫ s in 0..t, periodicDissipation N (periodicWeightedCoeffs w (g.coeff N s))) ≤
      periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N 0)) + C d * ∫ s in 0..t, (periodicMass N (periodicWeightedCoeffs w (g.coeff N s)))^2 := by
  let S := unitModes d N
  let r (k : Mode d) := torusAngularFrequency k
  let f (k : Mode d) (i : Fin d) (s : ℝ) := w k * ‖g.coeff N s k i‖
  let n (k : Mode d) (i : Fin d) (s : ℝ) := w k * ‖lerayMode k (transportMode N (g.coeff N s) k) i‖
  have hf (k i) : ContinuousOn (f k i) (Icc 0 t) := continuousOn_const.mul (tower_slice_continuousOn g N k i).norm
  have hn (k i) : ContinuousOn (n k i) (Icc 0 t) := continuousOn_const.mul (tower_forcing_continuousOn g N k i).norm
  have hki (k) (hk : k ∈ S) (i : Fin d) :
      (r k)⁻¹ * f k i t + ν * r k * (∫ s in 0..t, f k i s) ≤
      (r k)⁻¹ * f k i 0 + (r k)⁻¹ * ∫ s in 0..t, n k i s := by
    have H := mul_le_mul_of_nonneg_left (periodic_mode_dissipation hν g N hk i ht)
      (inv_nonneg.mpr (torusAngularFrequency_nonneg k))
    have hr : r k ≠ 0 := (angularFrequency_pos_of_mem hk).ne'
    have hmul : (r k)⁻¹ * (ν * r k^2) = ν * r k := by field_simp
    have H0 : (r k)⁻¹ * ‖g.coeff N t k i‖ + ν * r k * (∫ s in 0..t, ‖g.coeff N s k i‖) ≤
        (r k)⁻¹ * ‖g.coeff N 0 k i‖ + (r k)⁻¹ * ∫ s in 0..t, ‖lerayMode k (transportMode N (g.coeff N s) k) i‖ := by
      simpa only [mul_add, ← mul_assoc, hmul, r] using H
    dsimp only [f,n]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    calc
      _ = w k * ((r k)⁻¹ * ‖g.coeff N t k i‖ + ν * r k * (∫ s in 0..t, ‖g.coeff N s k i‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H0 (hw k)
      _ = _ := by ring
  have H := Finset.sum_le_sum (s := S) (fun k hk => Finset.sum_le_sum (s := Finset.univ) (fun i _ => hki k hk i))
  have hsum : periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N t)) + ν * (∫ s in 0..t, periodicDissipation N (periodicWeightedCoeffs w (g.coeff N s))) ≤
      periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N 0)) + ∫ s in 0..t, ∑ k ∈ S, (r k)⁻¹ * ∑ i, n k i s := by
    simp only [periodicInverseMass,periodicDissipation,mass,weighted_norm w hw]
    change (∑ k ∈ S, (r k)⁻¹ * ∑ i, f k i t) + ν * (∫ s in 0..t, ∑ k ∈ S, r k * ∑ i, f k i s) ≤
      (∑ k ∈ S, (r k)⁻¹ * ∑ i, f k i 0) + ∫ s in 0..t, ∑ k ∈ S, (r k)⁻¹ * ∑ i, n k i s
    rw [integral_modes S ht r f hf,integral_modes S ht (fun k => (r k)⁻¹) n hn]
    simpa only [Finset.sum_add_distrib,Finset.mul_sum,mul_assoc] using H
  apply hsum.trans
  apply add_le_add_right
  rw [← intervalIntegral.integral_const_mul]
  have hi {b : ℝ → ℝ} (h : ContinuousOn b (Icc 0 t)) : IntervalIntegrable b volume 0 t :=
    (uIcc_of_le ht ▸ h : ContinuousOn b (uIcc 0 t)).intervalIntegrable
  apply intervalIntegral.integral_mono_on ht
  · exact hi (continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (continuousOn_finsetSum _ (fun i _ => hn k i))))
  · simp only [periodicMass,mass,weighted_norm w hw]
    exact hi (continuousOn_const.mul ((continuousOn_finsetSum _ (fun k _ => continuousOn_finsetSum _ (fun i _ => hf k i))).pow 2))
  · intro s hs
    simpa only [n,r,S,periodicMass,Finset.mul_sum] using periodic_weighted_inverse_forcing N (g.coeff N s) w hw hadd (g.solenoidal N s hs.1) (g.support N s hs.1)

/-- Summing the mode equation on a native cutoff gives the inverse-mass
dissipation estimate with a nonlinear coefficient independent of the cutoff. -/
theorem periodic_inverse_mass_energy {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    periodicInverseMass N (g.coeff N t) + ν * (∫ s in 0..t, periodicDissipation N (g.coeff N s)) ≤
      periodicInverseMass N (g.coeff N 0) + C d * ∫ s in 0..t, (periodicMass N (g.coeff N s))^2 := by
  simpa only [weighted_one] using
    periodic_weighted_inverse_mass_energy hν g N (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => by simp) ht

/-- Small inverse mass at time zero bounds that mass for all times and
gives a time-uniform budget for the squared Fourier mass. -/
theorem periodic_weighted_mass_budget {d : ℕ} {ν : ℝ} (hν : 0 < ν) {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (N : ℕ)
    (w : Mode d → ℝ) (hw : ∀ k, 0 ≤ w k) (hadd : ∀ p q, w (p+q) ≤ w p * w q)
    (hsmall : C d * periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N 0)) < ν) {t : ℝ} (ht : 0 ≤ t) :
    periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N t)) + (ν - C d * periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N 0))) *
      (∫ s in 0..t, periodicDissipation N (periodicWeightedCoeffs w (g.coeff N s))) ≤ periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N 0)) ∧
      (∫ s in 0..t, (periodicMass N (periodicWeightedCoeffs w (g.coeff N s)))^2) ≤
        (periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N 0)))^2 / (ν - C d * periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N 0))) := by
  let A := fun s => periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N s))
  let B := fun s => periodicMass N (periodicWeightedCoeffs w (g.coeff N s))
  let D := fun s => periodicDissipation N (periodicWeightedCoeffs w (g.coeff N s))
  have hc (v : Mode d → ℝ) (T : ℝ) : ContinuousOn (fun s => ∑ k ∈ unitModes d N, v k * mass (periodicWeightedCoeffs w (g.coeff N s)) k) (Icc 0 T) := by
    simp only [weighted_mass w hw]
    exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      (tower_slice_continuousOn g N k i).norm))
  have hb (T : ℝ) : ContinuousOn B (Icc 0 T) := by
    simpa only [one_mul,B,periodicMass] using hc (fun _ => 1) T
  have hi {b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : ContinuousOn b (Icc 0 T)) : IntervalIntegrable b volume 0 T :=
    (uIcc_of_le hT ▸ h : ContinuousOn b (uIcc 0 T)).intervalIntegrable
  have H := inverseNorm_budget_of_integrated_energy (A := A) (B := B) (D := D) ht (C_pos d).le hsmall
    (fun s _ => ⟨Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (torusAngularFrequency_nonneg k)) (mass_nonneg _ _),
      Finset.sum_nonneg fun k _ => mul_nonneg (torusAngularFrequency_nonneg k) (mass_nonneg _ _)⟩)
    (fun s _ => periodic_mass_interpolation N (periodicWeightedCoeffs w (g.coeff N s)))
    (fun T hT => hi hT.1 (hc torusAngularFrequency T))
    (fun T hT => hi hT.1 ((hb T).pow 2))
    (fun T hT => periodic_weighted_inverse_mass_energy hν.le g N w hw hadd hT.1)
  exact H t ⟨ht,le_rfl⟩

/-- Small inverse mass at time zero bounds that mass for all times and
gives a time-uniform budget for the squared Fourier mass. -/
theorem periodic_tower_mass_budget {d : ℕ} {ν : ℝ} (hν : 0 < ν) {a : Coeff d}
    (g : PeriodicGalerkinTower ν a) (N : ℕ)
    (hsmall : C d * periodicInverseMass N (g.coeff N 0) < ν) {t : ℝ} (ht : 0 ≤ t) :
    periodicInverseMass N (g.coeff N t) + (ν - C d * periodicInverseMass N (g.coeff N 0)) *
      (∫ s in 0..t, periodicDissipation N (g.coeff N s)) ≤ periodicInverseMass N (g.coeff N 0) ∧
      (∫ s in 0..t, (periodicMass N (g.coeff N s))^2) ≤
        (periodicInverseMass N (g.coeff N 0))^2 / (ν - C d * periodicInverseMass N (g.coeff N 0)) := by
  simpa only [weighted_one] using
    periodic_weighted_mass_budget hν g N (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => by simp)
      (by simpa only [weighted_one] using hsmall) ht

/-- Inverse angular-frequency mass of the full physical datum. The zero
mode carries zero weight and admissible fields have mean zero. -/
noncomputable def periodicDatumInverseMass {d : ℕ} (a : Physical.Field d) : ℝ :=
  ∑' k : Mode d, (torusAngularFrequency k)⁻¹ * mass (Physical.coeff a) k

private theorem angularFrequency_inv_le_one {d : ℕ} (k : Mode d) :
    (torusAngularFrequency k)⁻¹ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk,torusAngularFrequency,latticeSq]
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hl : 0 < latticeSq k :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i))
  have hl' : 1 ≤ (latticeSq k : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ latticeSq k from hl)
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
    (Real.one_le_sqrt.mpr hl'))

private theorem summable_periodic_inverse_mass {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a) :
    Summable (fun k : Mode d => (torusAngularFrequency k)⁻¹ * mass (Physical.coeff a) k) := by
  have hc (i : Fin d) : Summable (fun k => ‖Physical.coeff a k i‖) := by
    simpa only [LatticeMoments.wienerWeight,pow_zero,one_mul] using LatticeMoments.physical_moment_summable a ha 0 i
  have hm : Summable (mass (Physical.coeff a)) := summable_sum (fun i _ => hc i)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (torusAngularFrequency_nonneg k)) (mass_nonneg _ k)) _ hm
  exact fun k => mul_le_of_le_one_left (mass_nonneg _ k) (angularFrequency_inv_le_one k)

/-- A single condition on the physical datum controls every cutoff and
every nonnegative time, with an explicit viscosity gap. -/
theorem periodic_uniform_mass_budget {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    {ν : ℝ} (hν : 0 < ν) (hsmall : C d * periodicDatumInverseMass a < ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    periodicInverseMass N (g.coeff N t) ≤ periodicDatumInverseMass a ∧
      (∫ s in 0..t, (periodicMass N (g.coeff N s))^2) ≤
        (periodicDatumInverseMass a)^2 / (ν - C d * periodicDatumInverseMass a) := by
  let A := periodicInverseMass N (g.coeff N 0)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ =>
    mul_nonneg (inv_nonneg.mpr (torusAngularFrequency_nonneg k)) (mass_nonneg _ k)
  have hA : A ≤ periodicDatumInverseMass a := by
    apply le_trans _ ((summable_periodic_inverse_mass a ha).sum_le_tsum (unitModes d N) fun k _ =>
      mul_nonneg (inv_nonneg.mpr (torusAngularFrequency_nonneg k)) (mass_nonneg _ k))
    apply Finset.sum_le_sum
    intro k hk
    simp only [mass,g.initial,if_pos hk,le_refl]
  have hgap := (mul_le_mul_of_nonneg_left hA (C_pos d).le).trans_lt hsmall
  obtain ⟨h,hB⟩ := periodic_tower_mass_budget hν g N hgap ht
  have hD : 0 ≤ ∫ s in 0..t, periodicDissipation N (g.coeff N s) :=
    intervalIntegral.integral_nonneg ht fun s _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (torusAngularFrequency_nonneg k) (mass_nonneg _ k)
  refine ⟨((le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hgap).le hD)).trans h).trans hA,hB.trans ?_⟩
  apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hA0 hA 2) (sub_pos.mpr hsmall)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hA (C_pos d).le) ν

private def periodicLength (k : Mode d) : ℝ := ∑ j : Fin d, |(k j : ℝ)|

private theorem periodicLength_nonneg (k : Mode d) : 0 ≤ periodicLength k :=
  Finset.sum_nonneg fun j _ => abs_nonneg (k j : ℝ)

private theorem periodicLength_add_le (p q : Mode d) : periodicLength (p + q) ≤ periodicLength p + periodicLength q := by
  unfold periodicLength
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simpa only [Pi.add_apply, Int.cast_add] using abs_add_le (p j : ℝ) (q j : ℝ)

private def periodicScaled (m : ℕ) (s : ℝ) (k : Mode d) : ℝ := (1 + s * periodicLength k) ^ m

private theorem periodicScaled_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : Mode d) :
    0 ≤ periodicScaled m s k :=
  pow_nonneg (add_nonneg zero_le_one (mul_nonneg hs (periodicLength_nonneg k))) m

private theorem periodicScaled_mul (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (p q : Mode d) :
    periodicScaled m s (p + q) ≤ periodicScaled m s p * periodicScaled m s q := by
  unfold periodicScaled
  rw [← mul_pow]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hs (periodicLength_nonneg _)))
  have ht := mul_le_mul_of_nonneg_left (periodicLength_add_le p q) hs
  have hpq := mul_nonneg (mul_nonneg hs (periodicLength_nonneg p)) (mul_nonneg hs (periodicLength_nonneg q))
  nlinarith only [ht, hpq]

private theorem periodicScaled_pow_le {s x : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 ≤ x)
    (m : ℕ) : (1 + s * x) ^ m ≤ 1 + s * ((1 + x) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 ≤ (1 + x) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hsm : 1 + s * ((1 + x) ^ m - 1) ≤ (1 + x) ^ m := by
      linarith only [mul_le_mul_of_nonneg_right hs1 hm]
    simp only [pow_succ]
    calc
      _ ≤ (1 + s * ((1 + x) ^ m - 1)) * (1 + s * x) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one (mul_nonneg hs hx))
      _ = 1 + s * ((1 + x) ^ m - 1) + (s * x) * (1 + s * ((1 + x) ^ m - 1)) := by ring
      _ ≤ 1 + s * ((1 + x) ^ m - 1) + (s * x) * (1 + x) ^ m :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsm (mul_nonneg hs hx))
      _ = _ := by ring

private theorem periodicScaled_lower (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : Mode d) :
    s ^ m * LatticeMoments.wienerWeight m k ≤ periodicScaled m s k := by
  change s ^ m * (1 + periodicLength k) ^ m ≤ (1 + s * periodicLength k) ^ m
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg hs (by linarith [periodicLength_nonneg k]))
  linarith only [hs1]

private theorem angular_le_length {d : ℕ} (k : Mode d) :
    torusAngularFrequency k ≤ (2 * Real.pi) * periodicLength k := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨periodicLength_nonneg k, ?_⟩
  have he : (latticeSq k : ℝ) = ∑ j : Fin d, |(k j : ℝ)|^2 := by
    simp [latticeSq,Int.cast_sum]
  rw [he,pow_two,periodicLength,Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => abs_nonneg (k l : ℝ)) hj) (abs_nonneg _)

/-- A positive viscosity gap for the unweighted inverse mass propagates
every polynomial Wiener moment at the same viscosity. The bound for an
order depends only on the physical datum, the viscosity and that order. -/
theorem periodic_uniform_all_orders {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    {ν : ℝ} (hν : 0 < ν) (hsmall : C d * periodicDatumInverseMass a < ν) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : PeriodicGalerkinTower ν (Physical.coeff a)) (N : ℕ) (t : ℝ),
      0 ≤ t → X N (LatticeMoments.wienerWeight m) (g.coeff N t) ≤ B := by
  let A := periodicDatumInverseMass a
  let W := LatticeMoments.wienerWeight (d := d) (m+1)
  let M := ∑' k, W k * mass (Physical.coeff a) k
  have hW (k) : 0 ≤ W k := LatticeMoments.weight_nonneg _ _
  have hM : 0 ≤ M := tsum_nonneg fun k => mul_nonneg (hW k) (mass_nonneg _ k)
  have hA : 0 ≤ A := tsum_nonneg fun k => mul_nonneg (inv_nonneg.mpr (torusAngularFrequency_nonneg k)) (mass_nonneg _ _)
  have hsum : Summable (fun k => W k * mass (Physical.coeff a) k) := by
    simp only [mass,Finset.mul_sum]
    exact summable_sum fun i _ => LatticeMoments.physical_moment_summable a ha (m+1) i
  have hden : 0 < 1 + C d * M := by linarith [mul_nonneg (C_pos d).le hM]
  let s := min 1 ((ν - C d * A) / (2 * (1 + C d * M)))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (sub_pos.mpr hsmall) (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hgap : C d * (A + s*M) < ν := by
    have H := (le_div_iff₀ (show 0 < 2 * (1 + C d * M) by positivity)).mp
      (show s ≤ (ν - C d * A) / (2 * (1 + C d * M)) from min_le_right _ _)
    change C d * A < ν at hsmall
    nlinarith only [H,hsmall,hs]
  let w := periodicScaled (d := d) (m+1) s
  have hw (k) : 0 ≤ w k := periodicScaled_nonneg _ hs.le _
  have hwle (k) : w k ≤ 1 + s * W k := by
    have H := periodicScaled_pow_le hs.le hs1 (periodicLength_nonneg k) (m+1)
    change (1 + s * periodicLength k)^(m+1) ≤ 1 + s * (1 + periodicLength k)^(m+1)
    linarith
  have hinit (g : PeriodicGalerkinTower ν (Physical.coeff a)) (N : ℕ) :
      periodicInverseMass N (periodicWeightedCoeffs w (g.coeff N 0)) ≤ A + s*M := by
    let v := Physical.coeff a
    let r := torusAngularFrequency (d := d)
    calc
      _ ≤ ∑ k ∈ unitModes d N, ((r k)⁻¹ * mass v k + s * (W k * mass v k)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [weighted_mass w hw]
        have h0 : mass (g.coeff N 0) k = mass v k := by simp [mass,g.initial, hk,v]
        rw [h0]
        have hi : 0 ≤ (r k)⁻¹ := inv_nonneg.mpr (torusAngularFrequency_nonneg k)
        have H := mul_le_mul_of_nonneg_left (hwle k) hi
        have J := mul_le_of_le_one_left (mul_nonneg hs.le (hW k)) (angularFrequency_inv_le_one k)
        change (r k)⁻¹ * (w k * mass v k) ≤ _
        calc
          _ = ((r k)⁻¹ * w k) * mass v k := (mul_assoc _ _ _).symm
          _ ≤ ((r k)⁻¹ + s * W k) * mass v k := by
            apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
            exact H.trans (by dsimp only [r] at *; linarith only [J])
          _ = _ := by ring
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        exact add_le_add ((summable_periodic_inverse_mass a ha).sum_le_tsum _ (fun k _ => mul_nonneg
          (inv_nonneg.mpr (torusAngularFrequency_nonneg k)) (mass_nonneg _ _)))
          (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun k _ => mul_nonneg (hW k) (mass_nonneg _ _))) hs.le)
  let K := (2 * Real.pi) / s^(m+1)
  have hK : 0 ≤ K := div_nonneg (by positivity) (pow_nonneg hs.le _)
  refine ⟨K * (A+s*M), mul_nonneg hK (add_nonneg hA (mul_nonneg hs.le hM)), ?_⟩
  intro g N t ht
  have h0 := hinit g N
  have hν0 := (mul_le_mul_of_nonneg_left h0 (C_pos d).le).trans_lt hgap
  have H := (periodic_weighted_mass_budget hν g N w hw (periodicScaled_mul _ hs.le) hν0 ht).1
  have hD : 0 ≤ ∫ s in 0..t, periodicDissipation N (periodicWeightedCoeffs w (g.coeff N s)) :=
    intervalIntegral.integral_nonneg ht fun t _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (torusAngularFrequency_nonneg k) (mass_nonneg _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (((le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hν0).le hD)).trans H).trans h0) hK)
  unfold X periodicInverseMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [weighted_mass w hw]
  have hr := angularFrequency_pos_of_mem hk
  have hscale := periodicScaled_lower (m+1) hs.le hs1 k
  have hfreq : torusAngularFrequency k ≤ (2 * Real.pi) * (1 + periodicLength k) :=
    (angular_le_length k).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hweight : LatticeMoments.wienerWeight m k * torusAngularFrequency k ≤ K * w k := by
    have Hj := mul_le_mul_of_nonneg_left hfreq (LatticeMoments.weight_nonneg m k)
    have Hk := mul_le_mul_of_nonneg_left hscale hK
    apply Hj.trans
    apply le_trans _ Hk
    change (1+periodicLength k)^m * (2*Real.pi*(1+periodicLength k)) ≤
      ((2*Real.pi)/s^(m+1)) * (s^(m+1)*(1+periodicLength k)^(m+1))
    rw [← mul_assoc (2*Real.pi/s^(m+1)),div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hw' := (le_div_iff₀ hr).mpr hweight
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hw' (mass_nonneg _ _)
    _ = _ := by rw [div_eq_mul_inv]; ring

end Measureman
#print axioms Measureman.periodic_transport_output_bound
#print axioms Measureman.periodic_inverse_forcing_bound

#print axioms Measureman.periodic_mass_interpolation
#print axioms Measureman.periodic_tower_inverse_forcing

#print axioms Measureman.periodic_mode_dissipation

#print axioms Measureman.periodic_inverse_mass_energy
#print axioms Measureman.periodic_tower_mass_budget

#print axioms Measureman.periodic_uniform_mass_budget

#print axioms Measureman.periodic_uniform_all_orders
