import SingularClosure.HighOrderRhs
import StrongMeasuremanCylinderBounds
import SingularClosure.HighOrderAccumulation

/-! Native estimates on the actual cutoff selected by a single finite-action test. -/

set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal Interval

namespace StrongMeasureman
noncomputable section

/-- The measured physical action controls the real squared coefficient integral. -/
theorem observed_square_integral_le (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hpass : action (torusDensity ν hν a) T n ≤ ENNReal.ofReal M) :
    (∫ t in (0 : ℝ)..T, canonicalD ν hν a n t ^ 2) ≤ ν ^ 3 * M := by
  let f := fun t => canonicalD ν hν a n t ^ 2 / ν ^ 3
  have hc : ContinuousOn f (Icc 0 T) :=
    (((canonicalD_continuousOn ν hν a n).pow 2).div_const _).mono (fun _ ht => ht.1)
  have heq : action (torusDensity ν hν a) T n = ENNReal.ofReal (∫ t in (0 : ℝ)..T, f t) := by
    unfold action torusDensity
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_compact isCompact_Icc)
      (ae_of_all _ (fun t => div_nonneg (sq_nonneg _) (by positivity)))).symm
  rw [heq] at hpass
  have h := (ENNReal.ofReal_le_ofReal_iff hM).mp hpass
  dsimp [f] at h
  rw [intervalIntegral.integral_div] at h
  simpa [mul_comm] using (div_le_iff₀ (pow_pos hν 3)).mp h

/-- Enstrophy and accumulated Laplacian energy for one observed solution,
without a budget premise on any other cutoff. -/
theorem single_cutoff_enstrophy :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ {a : Field} {N : ℕ}
      (g : GalerkinSolution ν a N) {T M : ℝ}, 0 ≤ T → 0 ≤ M →
      (∫ s in (0 : ℝ)..T, coefficientDissipation N (g.coeff s) ^ 2) ≤ M →
      ∀ t ∈ Icc (0 : ℝ) T, coefficientDissipation N (g.coeff t) +
        ν * (∫ s in (0 : ℝ)..t, coefficientLaplacianSquare N (g.coeff s)) ≤
        coefficientDissipation N (g.coeff 0) * Real.exp ((C / ν ^ 3) * M) := by
  obtain ⟨C, hC, hineq⟩ := GALERKIN_COEFFICIENT_ENSTROPHY_INEQUALITY
  refine ⟨C, hC, ?_⟩
  intro ν hν a N g T M hT hM hbudget
  let κ := C / ν ^ 3
  have hκ : 0 ≤ κ := div_nonneg hC.le (pow_nonneg hν.le _)
  let y := fun t => coefficientDissipation N (g.coeff t)
  let z := fun t => Real.sqrt (coefficientLaplacianSquare N (g.coeff t))
  let d := fun t => coefficientEnstrophyRate ν N (g.coeff t)
  have hy : ContinuousOn y (Icc 0 T) :=
    g.coefficientDissipation_continuousOn.mono (fun t ht => ht.1)
  have hz : ContinuousOn z (Icc 0 T) :=
    (Real.continuous_sqrt.comp_continuousOn
      g.coefficientLaplacianSquare_continuousOn).mono (fun t ht => ht.1)
  have hd : ContinuousOn d (Icc 0 T) :=
    g.coefficientEnstrophyRate_continuousOn.mono (fun t ht => ht.1)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt y (d t) t := by
    intro t ht
    exact (g.coefficientDissipation_hasDerivWithinAt ht.1.le).hasDerivAt
      (Ici_mem_nhds ht.1)
  have hcubic : ∀ t ∈ Ioo (0 : ℝ) T,
      d t + ν * (z t) ^ 2 ≤ κ * (y t) ^ 3 := by
    intro t ht
    obtain ⟨d', hd', hbound⟩ := hineq ν hν a N g t ht.1.le
    have heq : d t = d' := (hderiv t ht).unique
      (hd'.hasDerivAt (Ici_mem_nhds ht.1))
    dsimp only [z]
    rw [Real.sq_sqrt (coefficientLaplacianSquare_nonneg N (g.coeff t)), heq]
    exact hbound
  have h := CUBIC_ENERGY_OF_SQUARE_BUDGET hν hκ hT hM hy hz hd
    (fun t _ => coefficientDissipation_nonneg N (g.coeff t))
    le_rfl hderiv hcubic hbudget
  intro t ht
  have hzsq (s : ℝ) : (z s) ^ 2 = coefficientLaplacianSquare N (g.coeff s) :=
    Real.sq_sqrt (coefficientLaplacianSquare_nonneg N (g.coeff s))
  simpa only [hzsq] using h t ht


/-- Higher coefficient Sobolev energies along the measured path from an
integrated order-two bound. The constant depends only on the Sobolev order. -/
theorem single_cutoff_high_order (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ {a : Field} {N : ℕ}
      (g : GalerkinSolution ν a N) {T S : ℝ}, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, highOrderEnergy 2 N (g.coeff t)) ≤ S →
      ∀ t ∈ Icc (0 : ℝ) T, highOrderEnergy m N (g.coeff t) +
        ν * (∫ s in (0 : ℝ)..t, highOrderEnergy (m+1) N (g.coeff s)) ≤
        highOrderEnergy m N (g.coeff 0) * Real.exp (2*ν*T + C/ν*S) := by
  obtain ⟨C, hC, hineq⟩ := GALERKIN_HIGH_ORDER_DIFFERENTIAL_INEQUALITY m
  refine ⟨C, hC, ?_⟩
  intro ν hν a N g T S hT h2
  let M := 2 * ν * T + C / ν * S
  let y : ℝ → ℝ := fun t => highOrderEnergy m N (g.coeff t)
  let z : ℝ → ℝ := fun t => Real.sqrt (highOrderEnergy (m + 1) N (g.coeff t))
  let d : ℝ → ℝ := fun t => (-2 * ν) *
    (highOrderEnergy (m + 1) N (g.coeff t) - highOrderEnergy m N (g.coeff t)) -
      2 * highOrderNonlinearPower m N (g.coeff t)
  let A : ℝ → ℝ := fun t => 2 * ν + C / ν * highOrderEnergy 2 N (g.coeff t)
  have hy : ContinuousOn y (Icc 0 T) :=
    (g.highOrderEnergy_continuousOn m).mono (fun t ht => ht.1)
  have hz : ContinuousOn z (Icc 0 T) :=
    (Real.continuous_sqrt.comp_continuousOn
      (g.highOrderEnergy_continuousOn (m + 1))).mono (fun t ht => ht.1)
  have hE2 : ContinuousOn (fun t => highOrderEnergy 2 N (g.coeff t)) (Icc 0 T) :=
    (g.highOrderEnergy_continuousOn 2).mono (fun t ht => ht.1)
  have hA : ContinuousOn A (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul hE2)
  have hA_nonneg (t : ℝ) (_ht : t ∈ Icc 0 T) : 0 ≤ A t := by
    exact add_nonneg (mul_nonneg (by norm_num) hν.le)
      (mul_nonneg (div_nonneg hC.le hν.le) (highOrderEnergy_nonneg _ _ _))
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt y (d t) t :=
    (g.highOrderEnergy_balance m ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have hlinear (t : ℝ) (ht : t ∈ Ioo 0 T) :
      d t + ν * (z t) ^ 2 ≤ A t * y t := by
    obtain ⟨d', hd', hb⟩ := hineq ν hν a N g t ht.1.le
    have heq : d t = d' := (hderiv t ht).unique
      (hd'.hasDerivAt (Ici_mem_nhds ht.1))
    dsimp only [z]
    rw [Real.sq_sqrt (highOrderEnergy_nonneg _ _ _), heq]
    exact hb
  have hbudget : (∫ s in (0 : ℝ)..T, A s) ≤ M := by
    have hiE2 : IntervalIntegrable (fun t => highOrderEnergy 2 N (g.coeff t)) volume 0 T :=
      ((g.highOrderEnergy_continuousOn 2).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hT
    dsimp only [A, M]
    rw [intervalIntegral.integral_add (intervalIntegrable_const)
      (hiE2.const_mul (C / ν)), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h2 (div_nonneg hC.le hν.le)]
  have hb := LINEAR_ENERGY_OF_COEFFICIENT_BUDGET hν.le hT hy hz hA
    (fun t _ => highOrderEnergy_nonneg _ _ _) hA_nonneg
    le_rfl hderiv hlinear hbudget
  intro t ht
  have hzsq (s : ℝ) : (z s) ^ 2 = highOrderEnergy (m + 1) N (g.coeff s) :=
    Real.sq_sqrt (highOrderEnergy_nonneg _ _ _)
  simpa only [y, M, hzsq] using hb t ht

/-- The nonzero lattice spectrum controls the inhomogeneous order-two norm. -/
theorem highOrderEnergy_two_le_laplacian (N : ℕ) (c : FourierCoeff) :
    highOrderEnergy 2 N c ≤ 4 * coefficientLaplacianSquare N c := by
  simp only [highOrderEnergy, coefficientLaplacianSquare, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  rw [pow_mul, torusSobolevWeight_sq]
  have h := fourierLaplacianSymbol_ge_four_pi_sq hk
  have hp := Real.pi_gt_three
  let q := (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)
  change (1 + q)^2 ≤ 4 * q^2
  have hq : 1 ≤ q := by dsimp [q]; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3*q+1 by linarith)]

/-- A single passing native action bounds every Sobolev order on its entire
observation interval. Both constants are independent of the cutoff and datum. -/
theorem observed_action_high_order (m : ℕ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (ν : ℝ) (hν : 0 < ν)
      (a : SmoothDatum) (n : ℕ) {T M : ℝ}, 0 ≤ T → 0 ≤ M →
      action (torusDensity ν hν a) T n ≤ ENNReal.ofReal M →
      let g := canonicalFamily ν hν a n
      ∀ t ∈ Icc (0 : ℝ) T, highOrderEnergy m (n+1) (g.coeff t) +
        ν * (∫ s in (0 : ℝ)..t, highOrderEnergy (m+1) (n+1) (g.coeff s)) ≤
        highOrderEnergy m (n+1) (g.coeff 0) *
          Real.exp (2*ν*T + K/ν * (4 * canonicalD ν hν a n 0 * Real.exp (C*M) / ν)) := by
  obtain ⟨C,hC,hen⟩ := single_cutoff_enstrophy
  obtain ⟨K,hK,hhi⟩ := single_cutoff_high_order m
  refine ⟨C,K,hC,hK,?_⟩
  intro ν hν a n T M hT hM hp
  let g := canonicalFamily ν hν a n
  have hb := observed_square_integral_le ν hν a n hT hM hp
  have h := hen hν g hT (mul_nonneg (pow_nonneg hν.le 3) hM) hb T ⟨hT,le_rfl⟩
  have hex : C / ν^3 * (ν^3 * M) = C*M := by field_simp
  rw [hex] at h
  apply hhi hν g hT
  have hle := intervalIntegral.integral_mono_on (μ := volume) hT
    (((g.highOrderEnergy_continuousOn 2).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hT)
    (((g.coefficientLaplacianSquare_continuousOn.mono
      (fun t ht => ht.1)).intervalIntegrable_of_Icc hT).const_mul 4)
    (fun t _ => highOrderEnergy_two_le_laplacian (n+1) (g.coeff t))
  rw [intervalIntegral.integral_const_mul] at hle
  apply hle.trans
  apply (le_div_iff₀ hν).mpr
  change _ ≤ 4 * coefficientDissipation (n+1) (g.coeff 0) * Real.exp (C*M)
  nlinarith [coefficientDissipation_nonneg (n+1) (g.coeff T)]

private theorem modes_nested {N L : ℕ} (h : N ≤ L) : cutoffModes N ⊆ cutoffModes L := by
  intro k hk
  obtain ⟨_,hk0,hkN⟩ := (mem_cutoffModes_iff N k).mp hk
  exact mem_cutoffModes_of_freqSq_le hk0 (hkN.trans
    (pow_le_pow_left₀ (Int.natCast_nonneg N) (by exact_mod_cast h) 2))

private theorem energy_on_larger_cutoff {N L : ℕ} (h : N ≤ L) (m : ℕ)
    (c : FourierCoeff) (hs : ∀ k, k ∉ cutoffModes N → ∀ i, c k i = 0) :
    highOrderEnergy m L c = highOrderEnergy m N c := by
  unfold highOrderEnergy
  apply (Finset.sum_subset (modes_nested h) _).symm
  intro k _ hk
  simp [hs k hk]

/-- Every finer vector field evaluated at the observed state has squared
forcing in the additional modes at most a constant times H² energy squared
divided by the coarse squared wave number. -/
theorem finer_rhs_annulus_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {N L : ℕ}, N ≤ L → ∀ (ν : ℝ) (c : FourierCoeff),
      SpectralSolenoidal c → (∀ k, k ∉ cutoffModes N → ∀ i, c k i = 0) →
      ((2 * Real.pi)^2 * (N : ℝ)^2) *
        (∑ k ∈ cutoffModes L \ cutoffModes N, ∑ i : Fin 3,
          Complex.normSq (galerkinRhs ν L c k i)) ≤ B * (highOrderEnergy 2 N c)^2 := by
  obtain ⟨C,hC,htensor⟩ := FINITE_FOURIER_TENSOR_TAME_BOUND 2
  refine ⟨3*C,by positivity,?_⟩
  intro N L hNL ν c hc hs
  let d := lerayFourierCoeff (coefficientTransport L c)
  have he := (highOrderEnergy_leray_le 1 L (coefficientTransport L c)).trans
    (highOrderEnergy_transport_le_tensor 1 L c hc)
  have hsL (k : Frequency) (hk : k ∉ cutoffModes L) := hs k (fun h => hk (modes_nested hNL h))
  have hb := htensor L c hsL
  rw [energy_on_larger_cutoff hNL 2 c hs] at hb
  have hh : highOrderEnergy 1 L d ≤ 3 * C * (highOrderEnergy 2 N c)^2 := by
    exact he.trans (by nlinarith only [hb])
  refine le_trans ?_ hh
  unfold highOrderEnergy
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun k => ∑ i : Fin 3,
    torusSobolevWeight k ^ (2*1) * Complex.normSq (d k i)) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun k _ _ =>
      Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))))
  intro k hk
  obtain ⟨hkL,hkN⟩ := Finset.mem_sdiff.mp hk
  have hsq : (N : ℤ)^2 < galerkinFreqSq k := lt_of_not_ge
    (fun h => hkN (mem_cutoffModes_of_freqSq_le ((mem_cutoffModes_iff L k).mp hkL).2.1 h))
  have hkr : (N : ℝ)^2 ≤ (galerkinFreqSq k : ℝ) := by exact_mod_cast hsq.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hid : Complex.normSq (galerkinRhs ν L c k i) = Complex.normSq (d k i) := by
    simp [galerkinRhs,hs k hkN,d,lerayFourierCoeff]
  rw [hid]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  simp only [Nat.mul_one,torusSobolevWeight_sq]
  linarith [mul_le_mul_of_nonneg_left hkr (sq_nonneg (2*Real.pi))]

/-- The coarse path satisfies the finer ODE with an explicit defect: it
vanishes on the coarse modes and equals minus the fine RHS on the annulus. -/
theorem coarse_path_finer_equation {N L : ℕ} (hNL : N ≤ L) {ν : ℝ} {a : Field}
    (g : GalerkinSolution ν a N) {t : ℝ} (ht : 0 ≤ t) (k : Frequency) (i : Fin 3)
    (hkL : k ∈ cutoffModes L) :
    HasDerivWithinAt (fun s => g.coeff s k i)
      (galerkinRhs ν L (g.coeff t) k i -
        (if k ∈ cutoffModes L \ cutoffModes N then galerkinRhs ν L (g.coeff t) k i else 0))
      (Ici 0) t := by
  classical
  by_cases hk : k ∈ cutoffModes N
  · have htr : coefficientTransport L (g.coeff t) k = coefficientTransport N (g.coeff t) k := by
      funext j
      unfold coefficientTransport
      apply (Finset.sum_subset (modes_nested hNL) _).symm
      intro p _ hp
      simp [g.mode_support t ht p hp]
    simpa [galerkinRhs,htr,hk] using g.equation t ht k hk i
  · simp only [Finset.mem_sdiff,hkL,hk,not_false_eq_true,and_self,if_true,sub_self]
    exact (hasDerivWithinAt_const t (Ici 0) (0 : ℂ)).congr
      (fun s hs => g.mode_support s hs k hk i) (g.mode_support t ht k hk i)

/-- A finite observed action gives a quantitative bound for the actual
coarse-path ODE defect at every finer radius, uniformly throughout the slab. -/
theorem observed_action_finer_defect :
    ∃ B C K : ℝ, 0 < B ∧ 0 < C ∧ 0 < K ∧ ∀ (ν : ℝ) (hν : 0 < ν)
      (a : SmoothDatum) (n L : ℕ) {T M : ℝ}, n+1 ≤ L → 0 ≤ T → 0 ≤ M →
      action (torusDensity ν hν a) T n ≤ ENNReal.ofReal M →
      let g := canonicalFamily ν hν a n
      ∀ t ∈ Icc (0 : ℝ) T, cutoffEigenvalue n *
        (∑ k ∈ cutoffModes L \ cutoffModes (n+1), ∑ i : Fin 3,
          Complex.normSq (galerkinRhs ν L (g.coeff t) k i)) ≤
        B * (highOrderEnergy 2 (n+1) (g.coeff 0) *
          Real.exp (2*ν*T + K/ν * (4 * canonicalD ν hν a n 0 * Real.exp (C*M) / ν)))^2 := by
  obtain ⟨B,hB,hr⟩ := finer_rhs_annulus_bound
  obtain ⟨C,K,hC,hK,hh⟩ := observed_action_high_order 2
  refine ⟨B,C,K,hB,hC,hK,?_⟩
  intro ν hν a n L T M hNL hT hM hp g t ht
  apply (hr hNL ν (g.coeff t) (g.solenoidal t ht.1) (g.mode_support t ht.1)).trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply pow_le_pow_left₀ (highOrderEnergy_nonneg _ _ _)
  have he := hh ν hν a n hT hM hp t ht
  exact (le_add_of_nonneg_right (mul_nonneg hν.le
    (intervalIntegral.integral_nonneg_of_forall ht.1 (fun s => highOrderEnergy_nonneg _ _ _)))).trans he

end
end StrongMeasureman
