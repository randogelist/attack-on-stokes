import PriorityBase.TransverseMoments
import PriorityBase.TransverseRegularity
import MeasuremanPeriodicEnergy
import ModifiedNSE.AllDimensions
import ModifiedNSE.ViscosityUnion
import SingularClosure.LinearBudget

/-! Continuation estimates from the L¹ time integral of the angular
Fourier gradient on the actual unforced unit-torus Galerkin towers. -/
namespace PriorityBase.TransverseContinuation
open ModifiedNSE ModifiedNSE.Wiener Measureman MeasureTheory Set
noncomputable section
variable {d : ℕ}

private theorem freq_nonneg (k : Mode d) : 0 ≤ torusAngularFrequency k := by
  unfold torusAngularFrequency; positivity

private def B (N : ℕ) (v : Coeff d) : Coeff d := fun k => lerayMode k (transportMode N v k)

/-- Summing the true projected derivative of the transported input costs just
one angular derivative, with the dimension constant from the Leray projection. -/
theorem forcing_mass_le (N : ℕ) (v : Coeff d) (supp : ∀ q ∉ unitModes d N, ∀ i, v q i = 0) :
    periodicMass N (fun k => lerayMode k (transportMode N v k)) ≤
      C d * periodicMass N v * periodicDissipation N v := by
  let S := unitModes d N
  let b := fun q => torusAngularFrequency q * mass v q
  have hb (q) : 0 ≤ b q := mul_nonneg (freq_nonneg q) (mass_nonneg _ _)
  have sz (q) (hq : q ∉ S) : b q = 0 := by simp [b,mass,supp q hq]
  calc
    _ ≤ ∑ k ∈ S, C d * ∑ p ∈ S, mass v p * b (k-p) :=
      Finset.sum_le_sum fun k _ => TransverseMoments.transport_bound N v k
    _ = C d * ∑ k ∈ S, ∑ p ∈ S, mass v p * b (k-p) := (Finset.mul_sum ..).symm
    _ ≤ C d * ((∑ p ∈ S, mass v p) * ∑ q ∈ S, b q) := mul_le_mul_of_nonneg_left
      (TransverseMoments.convolution_le S (mass v) b (mass_nonneg v) hb sz) (C_pos d).le
    _ = _ := (mul_assoc ..).symm

private theorem coeff_cont {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ) (k i) :
    ContinuousOn (fun t => g.coeff N t k i) (Ici 0) := by
  by_cases hk : k ∈ unitModes d N
  · exact fun t ht => (g.equation N t ht k hk i).continuousWithinAt
  · exact continuousOn_const.congr (fun t ht => g.support N t ht k hk i)

private theorem forcing_cont {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ) (k i) :
    ContinuousOn (fun t => B N (g.coeff N t) k i) (Ici 0) := by
  have tr (j) : ContinuousOn (fun t => transportMode N (g.coeff N t) k j) (Ici 0) := by
    apply continuousOn_finsetSum
    intro p _
    exact (((continuousOn_finsetSum _ (fun l _ => (coeff_cont g N p l).mul continuousOn_const)).mul
      continuousOn_const).mul continuousOn_const).mul (coeff_cont g N (k-p) j)
  unfold B lerayMode
  split_ifs
  · exact continuousOn_const
  · exact (tr i).sub ((continuousOn_const.mul (continuousOn_finsetSum _
      (fun j _ => continuousOn_const.mul (tr j)))).div_const _)

private theorem mass_cont {v : ℝ → Coeff d} (h : ∀ k i, ContinuousOn (fun t => v t k i) (Ici 0))
    (N : ℕ) : ContinuousOn (fun t => periodicMass N (v t)) (Ici 0) := by
  exact continuousOn_finsetSum _ (fun k _ => continuousOn_finsetSum _ (fun i _ => (h k i).norm))

private theorem diss_cont {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ) :
    ContinuousOn (fun t => periodicDissipation N (g.coeff N t)) (Ici 0) :=
  continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul
    (continuousOn_finsetSum _ (fun i _ => (coeff_cont g N k i).norm)))


private theorem X_cont (N : ℕ) (w : Mode d → ℝ) {v : ℝ → Coeff d}
    (h : ∀ k i, ContinuousOn (fun t => v t k i) (Ici 0)) :
    ContinuousOn (fun t => X N w (v t)) (Ici 0) :=
  continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul
    (continuousOn_finsetSum _ (fun i _ => (h k i).norm)))

private theorem intX (N : ℕ) (w : Mode d → ℝ) {v : ℝ → Coeff d}
    (h : ∀ k i, ContinuousOn (fun t => v t k i) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, X N w (v s)) =
      ∑ k ∈ unitModes d N, w k * ∑ i, ∫ s in (0:ℝ)..t, ‖v s k i‖ := by
  have int {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) : IntervalIntegrable f volume 0 t :=
    (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  unfold X mass
  rw [intervalIntegral.integral_finsetSum (f := fun k s => w k * ∑ i, ‖v s k i‖) (fun k _ => int (continuousOn_const.mul
    (continuousOn_finsetSum _ (fun i _ => (h k i).norm))))]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun i _ => int (h k i).norm)]

private theorem weighted_energy {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (hν : 0 ≤ ν) (N : ℕ) (w : Mode d → ℝ) (hw : ∀ k, 0 ≤ w k) {t : ℝ} (ht : 0 ≤ t) :
    X N w (g.coeff N t) + ν * (∫ s in (0:ℝ)..t, Y N w (g.coeff N s)) ≤
      X N w a + ∫ s in (0:ℝ)..t, X N w (B N (g.coeff N s)) := by
  have freq (k : Mode d) : (torusAngularFrequency k)^2 = eigenvalue k := by
    have nonneg : 0 ≤ (latticeSq k : ℝ) := by
      exact_mod_cast (Finset.sum_nonneg (fun j _ => sq_nonneg (k j)) : 0 ≤ latticeSq k)
    rw [torusAngularFrequency, mul_pow, Real.sq_sqrt nonneg, eigenvalue]
  change X N w _ + ν * (∫ s in (0:ℝ)..t, X N (fun k => w k * eigenvalue k) (g.coeff N s)) ≤ _
  rw [intX N _ (coeff_cont g N) ht, intX N _ (forcing_cont g N) ht]
  unfold X mass
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro i _
  have bound := mul_le_mul_of_nonneg_left (periodic_mode_dissipation hν g N hk i ht) (hw k)
  rw [freq, g.initial, if_pos hk] at bound
  change _ ≤ _ at bound
  calc
    _ = w k * (‖g.coeff N t k i‖ + ν * eigenvalue k * (∫ s in (0:ℝ)..t, ‖g.coeff N s k i‖)) := by ring
    _ ≤ _ := bound.trans_eq (by rw [mul_add]; rfl)

private theorem gronwall {f G : ℝ → ℝ} {A T : ℝ} (hT : 0 ≤ T)
    (cf : ContinuousOn f (Ici 0)) (cG : ContinuousOn G (Ici 0))
    (pG : ∀ t ∈ Icc 0 T, 0 ≤ G t)
    (bound : ∀ t ∈ Icc 0 T, f t ≤ A + ∫ s in (0:ℝ)..t, G s * f s) :
    f T ≤ A * Real.exp (∫ s in (0:ℝ)..T, G s) := by
  let e (t : ℝ) := A + ∫ s in (0:ℝ)..t, G s * f s
  have cb : ContinuousOn (fun s => G s*f s) (Icc 0 T) := (cG.mul cf).mono Icc_subset_Ici_self
  have ce : ContinuousOn e (Icc 0 T) := by
    apply continuousOn_const.add
    rw [← uIcc_of_le hT] at cb ⊢
    exact intervalIntegral.continuousOn_primitive_interval cb.integrableOn_Icc
  have de (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt e (G t * f t) t := by
    apply HasDerivAt.const_add
    exact intervalIntegral.integral_hasDerivAt_right
      (((cG.mul cf).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (cb.mono Ioo_subset_Icc_self) t ht)
      (cb.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have anti := SingularClosure.linear_dissipation_integrating_factor_antitone
    (y := e) (z := fun _ => (0:ℝ)) hT (le_refl 0) ce continuousOn_const
    (cG.mono Icc_subset_Ici_self) pG de (fun t ht => by
      simpa only [zero_mul, add_zero] using mul_le_mul_of_nonneg_left
        (bound t (Ioo_subset_Icc_self ht)) (pG t (Ioo_subset_Icc_self ht)))
  have ht := anti (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) ⟨hT,le_rfl⟩ hT
  simp only [zero_mul, add_zero, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
    show e 0 = A by simp [e], Real.exp_neg, ← div_eq_mul_inv] at ht
  exact (bound T ⟨hT,le_rfl⟩).trans ((div_le_iff₀ (Real.exp_pos _)).mp ht)

private lemma oneX (N : ℕ) (v : Coeff d) : X N (fun _ => 1) v = periodicMass N v := by
  simp [X, periodicMass]

/-- At every cutoff, every viscosity ν ≥ 0, and every forward time, the
angular Fourier gradient controls the unweighted Fourier mass exponentially. -/
theorem periodicMass_le_exp_integral {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (hν : 0 ≤ ν) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    periodicMass N (g.coeff N t) ≤ periodicMass N a *
      Real.exp (C d * ∫ s in (0:ℝ)..t, periodicDissipation N (g.coeff N s)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply gronwall ht (mass_cont (coeff_cont g N) N) (continuousOn_const.mul (diss_cont g N))
    (fun s _ => mul_nonneg (C_pos d).le (Finset.sum_nonneg fun k _ =>
      mul_nonneg (freq_nonneg k) (mass_nonneg _ _)))
  intro s hs
  have h := weighted_energy g hν N (fun _ => 1) (fun _ => zero_le_one) hs.1
  simp only [oneX] at h
  have ny := intervalIntegral.integral_nonneg (μ := volume) hs.1 (fun t _ => Y_nonneg N _ (g.coeff N t) (fun _ => zero_le_one))
  have f := (le_add_of_nonneg_right (mul_nonneg hν ny)).trans h
  apply f.trans
  apply add_le_add_right
  have c1 := mass_cont (forcing_cont g N) N
  apply intervalIntegral.integral_mono_on hs.1
    ((c1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
    (((continuousOn_const.mul (diss_cont g N)).mul (mass_cont (coeff_cont g N) N)).mono Icc_subset_Ici_self
      |>.intervalIntegrable_of_Icc hs.1)
  intro r hr
  exact (forcing_mass_le N _ (g.support N r hr.1)).trans_eq (by simp only [Pi.mul_apply]; ring)


private theorem diffusion_absorb {ν x y b : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    b * Real.sqrt (x*y) ≤ ν*y + (b^2/(4*ν))*x := by
  rw [Real.sqrt_mul hx]
  have sq := sq_nonneg (2*ν*Real.sqrt y - b*Real.sqrt x)
  have ex := Real.sq_sqrt hx
  have ey := Real.sq_sqrt hy
  field_simp [hν.ne']
  nlinarith only [sq,show (2*ν*Real.sqrt y)^2 = 4*ν^2*y by rw [mul_pow, ey]; ring,
    show (b*Real.sqrt x)^2 = b^2*x by rw [mul_pow,ex], mul_self_nonneg (2*ν)]

private theorem D_nonneg (N : ℕ) (v : Coeff d) : 0 ≤ periodicDissipation N v :=
  Finset.sum_nonneg fun k _ => mul_nonneg (freq_nonneg k) (mass_nonneg _ _)

/-- Propagation of each polynomial moment on a time window with bounded
zero-order Wiener mass. Only the time integral of the angular gradient enters. -/
theorem moment_le_exp_integral {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (hν : 0 < ν)
    (s N : ℕ) {t A : ℝ} (ht : 0 ≤ t) (cap : ∀ r ∈ Icc 0 t, periodicMass N (g.coeff N r) ≤ A) :
    let w := LatticeMoments.wienerWeight (d := d) s
    let b := C d * 2^s
    X N w (g.coeff N t) ≤ X N w a * Real.exp
      (b * (∫ r in (0:ℝ)..t, periodicDissipation N (g.coeff N r)) + t * (b*A)^2/(4*ν)) := by
  intro w b
  let v := g.coeff N
  let x := fun r => X N w (v r)
  let y := fun r => Y N w (v r)
  let F := fun r => X N w (B N (v r))
  let D := fun r => periodicDissipation N (v r)
  let G := fun r => b * D r + (b*A)^2/(4*ν)
  have hw (k) : 0 ≤ w k := LatticeMoments.weight_nonneg _ _
  have hb : 0 ≤ b := mul_nonneg (C_pos d).le (by positivity)
  have cx : ContinuousOn x (Ici 0) := X_cont N w (coeff_cont g N)
  have cy : ContinuousOn y (Ici 0) := X_cont N (fun k => w k * eigenvalue k) (coeff_cont g N)
  have cf : ContinuousOn F (Ici 0) := X_cont N w (forcing_cont g N)
  have cd : ContinuousOn D (Ici 0) := diss_cont g N
  have cg : ContinuousOn G (Ici 0) := (continuousOn_const.mul cd).add continuousOn_const
  have gn r : 0 ≤ G r := add_nonneg (mul_nonneg hb (D_nonneg _ _)) (by positivity)
  have int {h : ℝ → ℝ} (c : ContinuousOn h (Ici 0)) {u : ℝ} (hu : 0 ≤ u) : IntervalIntegrable h volume 0 u :=
    (c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu
  have eq : (∫ r in (0:ℝ)..t, G r) = b * (∫ r in (0:ℝ)..t, D r) + t * (b*A)^2/(4*ν) := by
    rw [show (∫ r in (0:ℝ)..t, G r) = _ from intervalIntegral.integral_add (int (continuousOn_const.mul cd) ht)
      (g := fun _ => (b*A)^2/(4*ν)) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  change x t ≤ X N w a * Real.exp _
  rw [← eq]
  apply gronwall ht cx cg (fun r _ => gn r)
  intro u hu
  have budget := weighted_energy g hν.le N w hw hu.1
  change x u + ν * (∫ r in (0:ℝ)..u, y r) ≤ X N w a + ∫ r in (0:ℝ)..u, F r at budget
  have point (r) (hr : r ∈ Icc 0 u) : F r - ν*y r ≤ G r * x r := by
    have spatial := TransverseMoments.forcing_le s N (v r) (g.support N r hr.1)
    change F r ≤ b * (x r * D r + periodicMass N (v r) * Real.sqrt (x r * y r)) at spatial
    have p := mul_le_mul_of_nonneg_right (cap r ⟨hr.1, hr.2.trans hu.2⟩) (Real.sqrt_nonneg (x r*y r))
    have capF := mul_le_mul_of_nonneg_left p hb
    have diff := diffusion_absorb (b := b*A) hν (X_nonneg N w (v r) hw) (Y_nonneg N w (v r) hw)
    change _ ≤ (b*D r + (b*A)^2/(4*ν))*x r
    change _ ≤ ν * y r + (b*A)^2/(4*ν) * x r at diff
    linarith only [spatial,capF,diff]
  have paid := intervalIntegral.integral_mono_on hu.1 (int (cf.sub (continuousOn_const.mul cy)) hu.1)
    (int (cg.mul cx) hu.1) point
  change (∫ r in (0:ℝ)..u, F r - ν*y r) ≤ ∫ r in (0:ℝ)..u, G r*x r at paid
  rw [intervalIntegral.integral_sub (g := fun r => ν*y r) (int cf hu.1) (int (continuousOn_const.mul cy) hu.1),
    intervalIntegral.integral_const_mul] at paid
  linarith only [budget,paid]


/-- A common gradient-integral bound on arbitrarily late cutoffs gives a
uniform degree-d Wiener bound throughout the same closed time window. -/
theorem cofinal_X_of_gradient {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (hν : 0 < ν)
    (H : ℝ) (hH : 0 ≤ H) (K : ℝ)
    (hK : ∀ n : ℕ, ∃ N ≥ n, (∫ s in (0:ℝ)..H, periodicDissipation N (g.coeff N s)) ≤ K) :
    ∃ B : ℝ, ∀ n : ℕ, ∃ N ≥ n, ∀ t ∈ Icc 0 H,
      X N (LatticeMoments.wienerWeight d) (g.coeff N t) ≤ B := by
  let w := LatticeMoments.wienerWeight (d := d) d
  let A := ViscosityUnion.initialMoment a
  let M := A * Real.exp (C d * K)
  let b := C d * 2^d
  have bpos : 0 < b := mul_pos (C_pos d) (by positivity)
  have w1 (k : Mode d) : 1 ≤ w k := by
    apply one_le_pow₀
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg (k j : ℝ))
  have mass0 (N : ℕ) : periodicMass N (Physical.coeff a) ≤ A := by
    apply le_trans _ (ViscosityUnion.initial_X_le a ha N)
    exact Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (mass_nonneg _ _) (w1 k)
  refine ⟨A * Real.exp (b*K + H*(b*M)^2/(4*ν)), fun n => ?_⟩
  obtain ⟨N,hn,hN⟩ := hK n
  have on (r : ℝ) (hr : r ∈ Icc 0 H) :
      (∫ s in (0:ℝ)..r, periodicDissipation N (g.coeff N s)) ≤ K := by
    exact (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (Filter.Eventually.of_forall (fun s => D_nonneg N (g.coeff N s)))
      (((diss_cont g N).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hH)).trans hN
  have cap (r : ℝ) (hr : r ∈ Icc 0 H) : periodicMass N (g.coeff N r) ≤ M := by
    apply (periodicMass_le_exp_integral g hν.le N hr.1).trans
    exact mul_le_mul (mass0 N) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (on r hr) (C_pos d).le))
      (Real.exp_pos _).le (ViscosityUnion.initialMoment_nonneg a)
  refine ⟨N,hn,fun t ht => ?_⟩
  have bound := moment_le_exp_integral g hν d N ht.1 (fun r hr => cap r ⟨hr.1,hr.2.trans ht.2⟩)
  apply bound.trans
  refine mul_le_mul (ViscosityUnion.initial_X_le a ha N) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (ViscosityUnion.initialMoment_nonneg a)
  exact add_le_add (mul_le_mul_of_nonneg_left (on t ht) bpos.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)) (by positivity))

/-- Dimension-independent periodic continuation from the native angular Fourier
gradient. The bounded cofinal cutoff family may depend on the time horizon. -/
theorem regular_of_cofinal_gradient {ν : ℝ} {a : AllDimensions.PeriodicDatum d}
    (p : AllDimensions.PeriodicInputs ν a) (hν : 0 < ν)
    (gain : ∀ h : ℕ, ∃ K : ℝ, ∀ n : ℕ, ∃ N ≥ n,
      (∫ s in (0:ℝ)..((h:ℝ)+1), periodicDissipation N (p.tower.coeff N s)) ≤ K) :
    Periodic.Regular ν a.val := by
  apply TransverseRegularity.regular_of_cofinal_X p
  intro h
  obtain ⟨K,hK⟩ := gain h
  exact cofinal_X_of_gradient a.property p.tower hν ((h:ℝ)+1) (by positivity) K hK

/-- A single finite-horizon cofinal gradient bound puts the entire closed
time window strictly before the lifetime of the periodic maximal front. -/
theorem before_of_cofinal_gradient {ν : ℝ} {a : AllDimensions.PeriodicDatum d}
    (p : AllDimensions.PeriodicInputs ν a) (hν : 0 < ν) {H : ℝ} (hH : 0 < H)
    (K : ℝ) (gain : ∀ n : ℕ, ∃ N ≥ n,
      (∫ s in (0:ℝ)..H, periodicDissipation N (p.tower.coeff N s)) ≤ K) :
    ENNReal.ofReal H < p.lifetime := by
  apply (Periodic.peak_lt_top_iff_before p.tower p.estimates p.approximation hν hH).mp
  have bounded := cofinal_X_of_gradient a.property p.tower hν H hH.le K gain
  have cap := (cofinalPeakBound_iff_liminf_lt_top (modes := unitModes d) (c := p.tower.coeff) H).mp
    (TransverseRegularity.cofinalPeakBound_of_X p.tower.coeff H d (by omega) bounded)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top cap

end
end PriorityBase.TransverseContinuation
