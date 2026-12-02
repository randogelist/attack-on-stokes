import PriorityIdentities.FouriermanEuclideanMomentum
namespace Mejor.Fourierman
open FourierTransform MeasureTheory
open scoped FourierTransform SchwartzMap LineDeriv ContDiff
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℂ (Fin d)
open scoped BoundedContinuousFunction
noncomputable section
local notation "H" => Lp V 2 (volume : Measure X)
local notation "A" => Lp V 1 (volume : Measure X)
private abbrev wave (ξ : X) := fouriermanWave ξ.ofLp
private abbrev proj (ξ : X) := (ℂ ∙ wave ξ)ᗮ.starProjection

private theorem proj_mem (f : H) : MemLp (fun ξ => proj ξ (f ξ)) 2 volume := by
  apply (Lp.memLp f).of_le
  · simp_rw [proj, Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
    have hf := (Lp.stronglyMeasurable f).measurable
    unfold wave fouriermanWave
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with ξ
    exact ((proj ξ).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (Submodule.starProjection_norm_le _) (norm_nonneg _)).trans_eq (one_mul _))

private def lerayL2 : H →L[ℝ] H := by
  let L : H →ₗ[ℝ] H :=
    { toFun := fun f => (proj_mem f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(proj_mem (f + g)).coeFn_toLp, Lp.coeFn_add f g, (proj_mem f).coeFn_toLp,
          (proj_mem g).coeFn_toLp, Lp.coeFn_add ((proj_mem f).toLp _) ((proj_mem g).toLp _)] with x hs hfg hf hg h
        simp only [hs, h, hfg, Pi.add_apply, map_add, hf, hg]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(proj_mem (c • f)).coeFn_toLp, Lp.coeFn_smul c f, (proj_mem f).coeFn_toLp,
          Lp.coeFn_smul c ((proj_mem f).toLp _)] with x hs hcf hf h
        simpa only [RingHom.id_apply, hs, h, hcf, Pi.smul_apply, hf] using (proj x).map_smul_of_tower c (f x) }
  apply L.mkContinuous 1
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(proj_mem f).coeFn_toLp] with ξ h
  change ‖((proj_mem f).toLp _) ξ‖ ≤ _
  rw [h, one_mul]
  exact ((proj ξ).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (Submodule.starProjection_norm_le _) (norm_nonneg _)).trans_eq (one_mul _))

private theorem lerayL2_apply (f : H) : ⇑(lerayL2 f) =ᵐ[volume] fun ξ => proj ξ (f ξ) :=
  (proj_mem f).coeFn_toLp

private theorem integrating_factor_fin (μ : Measure X) [IsFiniteMeasure μ] {a t : ℝ} (hat : a ≤ t)
    (q : X →ᵇ ℝ) (U D : ℝ → Lp V 2 μ) (N : ℝ → Lp V 1 μ)
    (hc : ContinuousOn U (Set.Icc a t)) (hd : ∀ s ∈ Set.Ioo a t, HasDerivAt U (D s) s)
    (hN : IntervalIntegrable N volume a t)
    (hm : ∀ s ∈ Set.Ioo a t, ∀ᵐ ξ ∂μ, Real.exp ((s - t) * q ξ) • D s ξ + N s ξ =
      Real.exp ((s - t) * q ξ) • ((-q ξ) • U s ξ)) :
    ∀ᵐ ξ ∂μ, (∫ s in a..t, N s) ξ = Real.exp ((a - t) * q ξ) • U a ξ - U t ξ := by
  let W (s : ℝ) := NormedSpace.exp ((s - t) • q)
  have hw (s : ℝ) (ξ : X) : W s ξ = Real.exp ((s - t) * q ξ) := by
    let ev : (X →ᵇ ℝ) →+* ℝ :=
      { toFun := fun f => f ξ
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact (NormedSpace.map_exp ev (BoundedContinuousFunction.evalCLM ℝ ξ).continuous _).trans
      (congrFun Real.exp_eq_exp_ℝ _).symm
  have hw' (s : ℝ) : HasDerivAt W (W s * q) s := by
    exact (hasDerivAt_exp_smul_const q (s-t)).comp_sub_const s t
  let J := BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ
  let B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).holderL μ 2 2 1
  let Z (s : ℝ) := B (J (W s)) (U s)
  have coeff (w : X →ᵇ ℝ) (f : Lp V 2 μ) : ⇑(B (J w) f) =ᵐ[μ] fun ξ => w ξ • f ξ := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).coeFn_holder (r := 1) (J w) f,
      BoundedContinuousFunction.coeFn_toLp 2 μ ℝ w] with ξ h₁ h₂
    exact h₁.trans (congrArg (fun c : ℝ => c • f ξ) h₂)
  have hz : ContinuousOn Z (Set.Icc a t) :=
    ((B.continuous.comp (J.continuous.comp (continuous_iff_continuousAt.mpr fun s =>
      (hw' s).continuousAt))).continuousOn).clm_apply hc
  have hdZ (s : ℝ) (hs : s ∈ Set.Ioo a t) : HasDerivAt Z (-(N s)) s := by
    apply (ContinuousLinearMap.hasDerivAt_of_bilinear (B := B)
      (fun _ => J.hasFDerivAt.comp_hasDerivAt s (hw' s)) (fun _ => hd s hs)).congr_deriv
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (B (J (W s)) (D s)) (B (J (W s * q)) (U s)),
      coeff (W s) (D s), coeff (W s * q) (U s), Lp.coeFn_neg (N s), hm s hs] with ξ hh h₁ h₂ hn he
    simp only [Function.comp_apply]
    rw [hh, Pi.add_apply, h₁, h₂, hn, Pi.neg_apply]
    change W s ξ • D s ξ + (W s ξ * q ξ) • U s ξ = -(N s ξ)
    rw [hw]
    rw [neg_smul, smul_neg, smul_smul] at he
    calc
      _ = (Real.exp ((s-t) * q ξ) • D s ξ + N s ξ) +
          (Real.exp ((s-t) * q ξ) * q ξ) • U s ξ - N s ξ := by abel
      _ = _ := by rw [he]; abel
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hz hdZ hN.neg
  rw [intervalIntegral.integral_neg] at h
  have he : (∫ s in a..t, N s) = Z a - Z t := by simpa only [neg_neg, neg_sub] using congrArg Neg.neg h
  filter_upwards [Lp.coeFn_sub (Z a) (Z t), coeff (W a) (U a), coeff (W t) (U t)] with ξ hs ha ht
  rw [he, hs, Pi.sub_apply, show Z a ξ = _ from ha, show Z t ξ = _ from ht, hw, hw]
  simp

/-- Integrate a heat-filtered momentum identity on an actual strong physical
L² path. The time integral takes values in frequency L¹. -/
private theorem integrate_momentum {a t ν : ℝ} (hat : a ≤ t) (hν : 0 ≤ ν)
    (u ut : ℝ → H) (N : ℝ → A)
    (hc : ContinuousOn u (Set.Icc a t)) (hd : ∀ s ∈ Set.Ioo a t, HasDerivAt u (ut s) s)
    (hN : IntervalIntegrable N volume a t)
    (hsol : ∀ s ∈ Set.Icc a t, ∀ᵐ ξ ∂volume, proj ξ ((𝓕 (u s) : H) ξ) = (𝓕 (u s) : H) ξ)
    (hm : ∀ s ∈ Set.Ioo a t, ∀ᵐ ξ ∂volume, Real.exp (-(ν * (t-s)) * ‖wave ξ‖ ^ 2) •
      proj ξ ((𝓕 (ut s) : H) ξ) + N s ξ =
        Real.exp (-(ν * (t-s)) * ‖wave ξ‖ ^ 2) • ((-(ν * ‖wave ξ‖ ^ 2)) • (𝓕 (u s) : H) ξ)) :
    ∀ᵐ ξ ∂volume, (𝓕 (u t) : H) ξ = Real.exp (-(ν * (t-a)) * ‖wave ξ‖ ^ 2) •
      (𝓕 (u a) : H) ξ - (∫ s in a..t, N s) ξ := by
  let F : H →L[ℝ] H := lerayL2.comp ((Lp.fourierTransformₗᵢ X V).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  let q (ξ : X) := ν * ‖wave ξ‖ ^ 2
  have hq : Continuous q := by unfold q wave fouriermanWave; fun_prop
  let S (n : ℕ) := Metric.closedBall (0 : X) n ∩ {ξ | q ξ ≤ n}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_closedBall.inter (measurableSet_le hq.measurable measurable_const)
  have he (r : ℝ) (ξ : X) : (r-t) * q ξ = -(ν * (t-r)) * ‖wave ξ‖ ^ 2 := by dsimp [q]; ring
  have onSet (n : ℕ) : ∀ᵐ ξ ∂volume.restrict (S n), (𝓕 (u t) : H) ξ =
      Real.exp (-(ν * (t-a)) * ‖wave ξ‖ ^ 2) • (𝓕 (u a) : H) ξ - (∫ s in a..t, N s) ξ := by
    let μ := (volume : Measure X).restrict (S n)
    let : IsFiniteMeasure μ := ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top⟩
    let Q : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨fun ξ => min (q ξ) n, hq.min continuous_const⟩ n (by
      intro x y
      have h₁ (z : X) : 0 ≤ q z := mul_nonneg hν (sq_nonneg _)
      change |min (q x) n - min (q y) n| ≤ n
      exact abs_le.mpr ⟨by linarith [min_le_right (q y) (n : ℝ), le_min (h₁ x) (Nat.cast_nonneg n)],
        by linarith [min_le_right (q x) (n : ℝ), le_min (h₁ y) (Nat.cast_nonneg n)]⟩)
    have hQ : ∀ᵐ ξ ∂μ, Q ξ = q ξ := (ae_restrict_mem (hS n)).mono (fun _ hx => min_eq_left hx.2)
    let R := LpToLpRestrictCLM X V ℝ volume 2 (S n)
    let J := LpToLpRestrictCLM X V ℝ volume 1 (S n)
    have hR (f : H) : ⇑(R (F f)) =ᵐ[μ] fun ξ => proj ξ ((𝓕 f : H) ξ) :=
      (LpToLpRestrictCLM_coeFn ℝ (S n) _).trans (ae_restrict_le (lerayL2_apply (𝓕 f)))
    have eqn := integrating_factor_fin μ hat Q (fun s => R (F (u s))) (fun s => R (F (ut s))) (fun s => J (N s))
      ((R.comp F).continuous.comp_continuousOn hc)
      (fun s hs => (R.comp F).hasFDerivAt.comp_hasDerivAt s (hd s hs))
      ⟨J.integrable_comp hN.1, J.integrable_comp hN.2⟩ (by
        intro s hs
        filter_upwards [hQ, hR (ut s), hR (u s), LpToLpRestrictCLM_coeFn ℝ (S n) (N s),
          ae_restrict_le (hm s hs), ae_restrict_le (hsol s (Set.Ioo_subset_Icc_self hs))] with ξ hq' hd' hu' hn h hs'
        change J (N s) ξ = N s ξ at hn
        simpa only [hq', he, hd', hu', hn, hs'] using h)
    rw [J.intervalIntegral_comp_comm hN] at eqn
    filter_upwards [eqn, hQ, hR (u t), hR (u a), LpToLpRestrictCLM_coeFn ℝ (S n) (∫ s in a..t, N s),
      ae_restrict_le (hsol t ⟨hat, le_rfl⟩), ae_restrict_le (hsol a ⟨le_rfl, hat⟩)] with ξ h hq' ht ha hn hst hsa
    rw [hq', he, ht, ha, hst, hsa, hn] at h
    rw [h]; abel
  filter_upwards [ae_all_iff.mpr (fun n => (ae_restrict_iff' (hS n)).1 (onSet n))] with ξ h
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖ξ‖ (q ξ))
  exact h n ⟨Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using (le_max_left _ _).trans hn),
    (le_max_right _ _).trans hn⟩

variable (d) in
/-- A physical whole-space front on the elapsed interval [0,b]. The velocity
uses a spatially differentiable representative and the time derivative is
taken in the finite-energy norm. -/
structure FouriermanEuclideanFront (ν b : ℝ) where
  velocity : ℝ → X → V
  finiteEnergy : ∀ s, MemLp (velocity s) 2 volume
  rate : ℝ → H
  pressure : ℝ → X → ℂ
  gradient : ℝ → X → V
  timeContinuous : ContinuousOn (fun s => (finiteEnergy s).toLp (velocity s)) (Set.Icc 0 b)
  timeDerivative : ∀ s ∈ Set.Ioo 0 b, HasDerivAt (fun r => (finiteEnergy r).toLp (velocity r)) (rate s) s
  smoothVelocity : ∀ s ∈ Set.Icc 0 b, ContDiff ℝ 2 (velocity s)
  firstL2 : ∀ s ∈ Set.Icc 0 b, MemLp (fderiv ℝ (velocity s)) 2 volume
  secondL2 : ∀ s ∈ Set.Ioo 0 b, MemLp (fderiv ℝ (fderiv ℝ (velocity s))) 2 volume
  smoothPressure : ∀ s ∈ Set.Ioo 0 b, ContDiff ℝ 2 (pressure s)
  gradient_eq : ∀ s ∈ Set.Ioo 0 b, ∀ x j, gradient s x j = fderiv ℝ (pressure s) x (EuclideanSpace.single j 1)
  gradientL2 : ∀ s ∈ Set.Ioo 0 b, MemLp (gradient s) 2 volume
  pressureHessianL2 : ∀ s ∈ Set.Ioo 0 b, ∀ i j : Fin d, MemLp (fun x =>
    fderiv ℝ (fun y => gradient s y j) x (EuclideanSpace.single i 1)) 2 volume
  divergence : ∀ s ∈ Set.Icc 0 b, ∀ᵐ x ∂volume,
    ∑ j : Fin d, fderiv ℝ (fun y => velocity s y j) x (EuclideanSpace.single j 1) = 0
  momentum : ∀ s ∈ Set.Ioo 0 b, ∀ᵐ x ∂volume, rate s x +
    (∑ j : Fin d, fderiv ℝ (fun y => (velocity s y j) • velocity s y) x (EuclideanSpace.single j 1)) +
    gradient s x = ν • ∑ j : Fin d, fderiv ℝ (fun y => fderiv ℝ (velocity s) y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1)

variable {ν b : ℝ}
abbrev FouriermanEuclideanFront.velocityL2 (v : FouriermanEuclideanFront d ν b) (s : ℝ) := (v.finiteEnergy s).toLp (v.velocity s)
open FouriermanEuclideanFront (velocityL2)
private theorem wave_measurable : Measurable (wave (d := d)) := by unfold wave fouriermanWave; fun_prop

private theorem solenoidal (v : FouriermanEuclideanFront d ν b) {s : ℝ} (hs : s ∈ Set.Icc 0 b) :
    ∀ᵐ ξ ∂volume, proj ξ ((𝓕 (velocityL2 v s) : H) ξ) = (𝓕 (velocityL2 v s) : H) ξ := by
  let u := v.velocity s
  have hd := (v.smoothVelocity s hs).differentiable (by decide)
  apply fourierman_euclidean_solenoidal u (v.finiteEnergy s) hd _ (v.divergence s hs)
  intro j
  let e : X := EuclideanSpace.single j 1
  let B := (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).restrictScalars ℝ
  have h := (v.firstL2 s hs).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ V e)
  apply (h.continuousLinearMap_comp B).ae_eq
  filter_upwards with x
  exact (congrArg (fun T : X →L[ℝ] ℂ => T e) ((B.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv)).symm

/-- The conservative physical equation on a compact front gives the elapsed
Duhamel formula for its Plancherel velocity. The convection integral is a
Bochner integral in frequency L¹. -/
theorem fourierman_euclidean_front_duhamel (v : FouriermanEuclideanFront d ν b) (hν : 0 < ν)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 b) (F : ℝ → A)
    (hF : ∀ s ∈ Set.Ioo 0 t, ⇑(F s) =ᵐ[volume] ⇑(𝓕 (velocityL2 v s) : H))
    (hN : IntervalIntegrable (fouriermanLaggedConvection volume wave wave_measurable hν t F F) volume 0 t) :
    ∀ᵐ ξ ∂volume, (𝓕 (velocityL2 v t) : H) ξ = Real.exp (-(ν * t * ‖wave ξ‖ ^ 2)) • (𝓕 (velocityL2 v 0) : H) ξ -
      (∫ s in (0 : ℝ)..t, fouriermanLaggedConvection volume wave wave_measurable hν t F F s) ξ := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 b := Set.Icc_subset_Icc_right ht.2
  have hsub' (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : s ∈ Set.Ioo 0 b := ⟨hs.1, hs.2.trans_le ht.2⟩
  have eqn := integrate_momentum ht.1.le hν.le (velocityL2 v) v.rate _
    (v.timeContinuous.mono hsub) (fun s hs => v.timeDerivative s (hsub' s hs)) hN
    (fun s hs => solenoidal v (hsub hs)) (by
      intro s hs
      have hi := hsub' s hs
      have hc := Set.Ioo_subset_Icc_self hi
      have hf : Integrable (𝓕 (velocityL2 v s) : H) := (L1.integrable_coeFn (F s)).congr (hF s hs)
      have hA : hf.toL1 _ = F s := Lp.ext (hf.coeFn_toL1.trans (hF s hs).symm)
      have h := fourierman_euclidean_physical_momentum (v.velocity s) (v.rate s) (v.gradient s) (v.pressure s) ν
        (v.finiteEnergy s) (Lp.memLp _) (v.gradientL2 s hi) (v.smoothVelocity s hc) (v.smoothPressure s hi)
        (v.gradient_eq s hi) (v.pressureHessianL2 s hi) (v.firstL2 s hc) (v.secondL2 s hi) hf
        (mul_pos hν (sub_pos.mpr hs.2)) (v.divergence s hc) (v.momentum s hi)
      have hrate : (Lp.memLp (v.rate s)).toLp _ = v.rate s := Lp.ext (Lp.memLp _).coeFn_toLp
      simpa only [fouriermanLaggedConvection, dif_pos hs.2, hrate, hA] using h)
  simpa only [sub_zero, neg_mul] using eqn

/-- The measured restart agrees with the physical Plancherel velocity on
their whole common interval, for a front whose amplitudes are continuous in
L¹ on the compact window. -/
theorem fourierman_euclidean_restart_on_front [NeZero d] (v : FouriermanEuclideanFront d ν b)
    (hν : 0 < ν) (hb : 0 ≤ b) (F : ℝ → A) (hc : ContinuousOn F (Set.Icc 0 b))
    (hF : ∀ s ∈ Set.Ioc 0 b, ⇑(F s) =ᵐ[volume] ⇑(𝓕 (velocityL2 v s) : H))
    (hQ : Integrable (fun ξ : X => ‖ξ‖ ^ (d-1) * ‖(𝓕 (velocityL2 v 0) : H) ξ‖ ^ 2)) :
    let f := (𝓕 (velocityL2 v 0) : H)
    let Q := ∫ ξ : X, ‖ξ‖ ^ (d-1) * ‖f ξ‖ ^ 2
    let M := fouriermanSliceSize ((d : ℝ) * volume.real (Metric.ball (0 : X) 1)) ν Q
    let h := fouriermanRestartTime ν M
    ∃ G U : FouriermanPath h A, ‖G‖ ≤ M ∧ ‖U‖ ≤ 2*M ∧
      (∀ t : Set.Ioc (0 : ℝ) h, ⇑(G t) =ᵐ[volume] fun ξ => t.val ^ (1/4:ℝ) •
        (Real.exp (-(ν * t * ‖wave ξ‖ ^ 2)) • f ξ)) ∧
      U = G - fouriermanPathDuhamel (h := h) (volume : Measure X) (wave (d := d)) wave_measurable hν
        (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le U U ∧
      ∀ t ∈ Set.Ioc 0 (min b h), fouriermanUnweight U t = F t ∧
        𝓕⁻ (⇑(fouriermanUnweight U t : A)) = v.velocity t ∧
        ∀ x : X, ‖v.velocity t x‖ ≤ t ^ (-(1/4:ℝ)) * (2*M) := by
  intro f Q M h
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hh : 0 ≤ h := (fourierman_restart_time_pos hν hM).le
  obtain ⟨G, hG, heat, U, ⟨hU, hfix⟩, _⟩ := fourierman_euclidean_restart hν f (Lp.stronglyMeasurable f).measurable hQ
  refine ⟨G, U, hG, hU, heat, hfix, ?_⟩
  let z := min b h
  have hz : 0 ≤ z := le_min hb hh
  have hzb : z ≤ b := min_le_left _ _
  have hzh : z ≤ h := min_le_right _ _
  let Y (s : ℝ) := s ^ (1/4:ℝ) • F s
  have hY : ContinuousOn Y (Set.Icc 0 z) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/4:ℝ))).continuousOn.smul (hc.mono (Set.Icc_subset_Icc_right hzb))
  let C := BoundedContinuousFunction.mkOfCompact (⟨_, hY.domRestrict⟩ : C(Set.Icc (0:ℝ) z, A))
  let W : FouriermanPath z A := C.compContinuous ⟨Set.inclusion Set.Ioc_subset_Icc_self, continuous_inclusion _⟩
  have val (r : Set.Ioc (0:ℝ) z) : W r = r.val ^ (1/4:ℝ) • F r.val := rfl
  have unweight {s : ℝ} (hs : s ∈ Set.Ioc 0 z) : fouriermanUnweight W s = F s := by
    rw [fouriermanUnweight, dif_pos hs, val, smul_smul, ← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero, one_smul]
  let G' := fouriermanPathRestrict hzh G
  let U' := fouriermanPathRestrict hzh U
  have wfix : W = G' - fouriermanPathDuhamel (volume : Measure X) (wave (d := d)) wave_measurable hν hz W W := by
    apply (fourierman_mild_iff_elapsed (volume : Measure X) (wave (d := d)) wave_measurable hν hz _ _).2
    intro t
    let N := fouriermanLaggedConvection (volume : Measure X) (wave (d := d)) wave_measurable hν t.val (fouriermanUnweight W) (fouriermanUnweight W)
    have hN := (fourierman_elapsed_duhamel (volume : Measure X) (wave (d := d)) wave_measurable hν hz W W t).1
    have ht : t.val ∈ Set.Ioc 0 b := ⟨t.property.1, t.property.2.trans hzb⟩
    have hs : t.val ∈ Set.Ioc 0 h := ⟨t.property.1, t.property.2.trans hzh⟩
    have eqn := fourierman_euclidean_front_duhamel v hν ht (fouriermanUnweight W) (by
      intro r hr
      rw [unweight ⟨hr.1, hr.2.le.trans t.property.2⟩]
      exact hF r ⟨hr.1, hr.2.le.trans ht.2⟩) hN
    rw [unweight t.property]
    apply Lp.ext
    have hfree : ⇑(fouriermanUnweight G' t.val) =ᵐ[volume] fun ξ => Real.exp (-(ν*t.val*‖wave ξ‖^2)) • f ξ := by
      rw [fouriermanUnweight, dif_pos t.property]
      change ⇑(t.val ^ (-(1/4:ℝ)) • G ⟨t.val,hs⟩) =ᵐ[volume] _
      filter_upwards [Lp.coeFn_smul (t.val^(-(1/4:ℝ))) (G ⟨t.val,hs⟩), heat ⟨t.val,hs⟩] with ξ h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, smul_smul, ← Real.rpow_add t.property.1, neg_add_cancel, Real.rpow_zero, one_smul]
    filter_upwards [eqn, hF t.val ht, hfree, Lp.coeFn_sub (fouriermanUnweight G' t.val) (∫ s in (0:ℝ)..t.val, N s)] with ξ he hf hg hs'
    change F t.val ξ = (fouriermanUnweight G' t.val - ∫ s in (0:ℝ)..t.val, N s) ξ
    rw [hs', Pi.sub_apply, hg, hf]
    exact he
  have hsmall : (z ^ (1/4:ℝ) / Real.sqrt ν * Real.pi) * M ≤ 1/8 := by
    refine le_trans ?_ (fourierman_restart_time_small hν hM)
    change _ ≤ (h ^ (1/4:ℝ) / Real.sqrt ν * Real.pi) * M
    gcongr
  have eqW := fourierman_mild_unique_of_zero_trace (volume : Measure X) (wave (d := d)) wave_measurable hν hz G' U' W
    ((fourierman_restrict_norm hzh G).trans hG) ((fourierman_restrict_norm hzh U).trans hU)
    hsmall (congrArg (fouriermanPathRestrict hzh) hfix) wfix (fun s => ‖Y s‖) hY.norm
    (by simp [Y]) (fun t => rfl)
  intro t ht
  have hmatch : fouriermanUnweight U t = F t := by
    rw [← unweight ht, eqW, fouriermanUnweight, dif_pos (show t ∈ Set.Ioc 0 h from ⟨ht.1, ht.2.trans hzh⟩),
      fouriermanUnweight, dif_pos ht]
    rfl
  have hb' : t ∈ Set.Ioc 0 b := ⟨ht.1, ht.2.trans hzb⟩
  have he := fourierman_euclidean_synthesis (v.velocity t) (v.finiteEnergy t)
    (v.smoothVelocity t (Set.Ioc_subset_Icc_self hb')).continuous (F t) (hF t hb')
  rw [← hmatch] at he
  refine ⟨hmatch, he, fun x => ?_⟩
  calc
    ‖v.velocity t x‖ = ‖(𝓕⁻ (⇑(fouriermanUnweight U t : A))) x‖ := by rw [he]
    _ ≤ ∫ ξ : X, ‖fouriermanUnweight U t ξ‖ := by
      exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (-innerₗ X) _ _
    _ = ‖fouriermanUnweight U t‖ := (L1.norm_eq_integral_norm _).symm
    _ ≤ _ := by
      have hh' : t ∈ Set.Ioc 0 h := ⟨ht.1, ht.2.trans hzh⟩
      rw [fouriermanUnweight, dif_pos hh', norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      exact mul_le_mul_of_nonneg_left ((U.norm_coe_le_norm _).trans hU) (Real.rpow_nonneg ht.1.le _)

/-- One spatial application of 1−Δ, expressed with physical coordinate
derivatives of the input and an almost-everywhere identity for the output. -/
structure FouriermanEuclideanResolventStep (u v : X → V) : Prop where
  smooth : Differentiable ℝ u
  firstL2 : ∀ j : Fin d, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) 2 volume
  firstSmooth : ∀ j : Fin d, Differentiable ℝ (fun x => fderiv ℝ u x (EuclideanSpace.single j 1))
  secondL2 : ∀ j : Fin d, MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1))
    x (EuclideanSpace.single j 1)) 2 volume
  resolvent : ∀ᵐ x ∂volume, v x = u x - ∑ j : Fin d, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1))
    x (EuclideanSpace.single j 1)

private abbrev symbol (ξ : X) := 1 + (2 * Real.pi * ‖ξ‖) ^ 2
private theorem resolvent_fourier {u v : X → V} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (step : FouriermanEuclideanResolventStep u v) :
    ∀ᵐ ξ ∂volume, (𝓕 (hv.toLp v) : H) ξ = symbol ξ • (𝓕 (hu.toLp u) : H) ξ := by
  obtain ⟨hl, hm⟩ := fourierman_euclidean_physical_laplacian u hu step.smooth step.firstL2 step.firstSmooth step.secondL2
  let L := hl.toLp _
  have he : hv.toLp v = hu.toLp u - L := by
    apply Lp.ext
    filter_upwards [hv.coeFn_toLp, hu.coeFn_toLp, hl.coeFn_toLp, Lp.coeFn_sub (hu.toLp u) L,
      step.resolvent] with x h₁ h₂ h₃ hs hx
    rw [h₁, hs, Pi.sub_apply, h₂, show L x = _ from h₃]
    exact hx
  have he' : (𝓕 (hv.toLp v) : H) = 𝓕 (hu.toLp u) - 𝓕 L := by
    rw [he]
    exact (Lp.fourierTransformₗᵢ X V).map_sub _ _
  filter_upwards [hm, Lp.coeFn_sub (𝓕 (hu.toLp u) : H) (𝓕 L)] with ξ hx hs
  rw [he', hs, Pi.sub_apply, show (𝓕 L : H) ξ = _ from hx, neg_smul, sub_neg_eq_add, symbol, add_smul, one_smul]

private theorem inverse_symbol_L2 : MemLp (fun ξ : X => (symbol ξ ^ (d+1))⁻¹) 2 volume := by
  let k := 2 * (d+1)
  have hi : Integrable (fun ξ : X => (1 + ‖ξ‖^2) ^ (-(2 * (k:ℝ)) / 2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    rw [finrank_euclideanSpace_fin]
    dsimp [k]; push_cast; linarith
  apply (memLp_two_iff_integrable_sq (by unfold symbol; fun_prop)).2
  apply hi.mono' (by unfold symbol; fun_prop)
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), inv_pow, ← pow_mul, Nat.mul_comm (d+1) 2,
    show -(2 * (k:ℝ)) / 2 = -(k:ℝ) by ring, Real.rpow_neg (by positivity), Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  dsimp [symbol]
  have h : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [Real.pi_gt_three, norm_nonneg ξ, mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ 2*Real.pi-1) (norm_nonneg ξ)]
  nlinarith [sq_le_sq' (by linarith [norm_nonneg ξ]) h]

/-- Compact-time L² continuity of the top physical iterate of 1−Δ supplies
both the continuous L¹ Fourier amplitudes and the initial restart budget. -/
theorem fourierman_euclidean_amplitude_of_derivatives (hb : 0 ≤ b) (R : ℕ → ℝ → X → V)
    (hR : ∀ n s, MemLp (R n s) 2 volume)
    (hstep : ∀ n < d+1, ∀ s ∈ Set.Icc 0 b, FouriermanEuclideanResolventStep (R n s) (R (n+1) s))
    (htop : ContinuousOn (fun s => (hR (d+1) s).toLp _) (Set.Icc 0 b)) :
    (∃ F : ℝ → A, ContinuousOn F (Set.Icc 0 b) ∧ ∀ s ∈ Set.Icc 0 b,
      ⇑(F s) =ᵐ[volume] ⇑(𝓕 ((hR 0 s).toLp _) : H)) ∧
    Integrable (fun ξ : X => ‖ξ‖^(d-1) * ‖(𝓕 ((hR 0 0).toLp _) : H) ξ‖^2) := by
  let U (n : ℕ) (s : ℝ) := (𝓕 ((hR n s).toLp _) : H)
  have idn (s : ℝ) (hs : s ∈ Set.Icc 0 b) (n : ℕ) (hn : n ≤ d+1) :
      ∀ᵐ ξ ∂volume, U n s ξ = symbol ξ ^ n • U 0 s ξ := by
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [resolvent_fourier (hR n s) (hR (n+1) s) (hstep n (Nat.lt_of_succ_le hn) s hs),
        ih (Nat.le_of_succ_le hn)] with ξ h hx
      rw [show U (n+1) s ξ = _ from h, hx, smul_smul, pow_succ']
  have hspos (ξ : X) : 0 < symbol ξ := by dsimp [symbol]; positivity
  let W := (inverse_symbol_L2 (d := d)).toLp _
  let B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).holderL (volume : Measure X) 2 2 1 W
  constructor
  · refine ⟨fun s => B (U (d+1) s), B.continuous.comp_continuousOn
      ((Lp.fourierTransformₗᵢ X V).continuous.comp_continuousOn htop), ?_⟩
    intro s hs
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).coeFn_holder W (U (d+1) s) (r := 1),
      (inverse_symbol_L2 (d := d)).coeFn_toLp, idn s hs (d+1) le_rfl] with ξ h hw hx
    change B (U (d+1) s) ξ = U 0 s ξ
    change B (U (d+1) s) ξ = W ξ • U (d+1) s ξ at h
    rw [h, show W ξ = _ from hw, hx, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (hspos ξ).ne'), one_smul]
  · have hi := (Lp.memLp (U (d+1) 0)).norm.integrable_sq
    apply hi.mono' (by
      have hm := (Lp.stronglyMeasurable (U 0 0)).measurable
      change AEStronglyMeasurable (fun ξ : X => ‖ξ‖ ^ (d-1) * ‖U 0 0 ξ‖ ^ 2) volume
      fun_prop)
    filter_upwards [idn 0 ⟨le_rfl, hb⟩ (d+1) le_rfl] with ξ hx
    change ‖‖ξ‖^(d-1) * ‖U 0 0 ξ‖^2‖ ≤ ‖U (d+1) 0 ξ‖^2
    rw [Real.norm_of_nonneg (by positivity), hx, norm_smul, mul_pow, Real.norm_of_nonneg (pow_nonneg (hspos ξ).le _), ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₁ : 1 ≤ symbol ξ := by dsimp [symbol]; nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖)]
    have hr : ‖ξ‖ ≤ symbol ξ := by
      have h : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ 2*Real.pi-1) (norm_nonneg ξ)]
      dsimp [symbol]; nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖ - 1)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hr _).trans (pow_le_pow_right₀ h₁ (by omega))

set_option maxHeartbeats 1000000 in
/-- A hierarchy of physical 1−Δ iterates identifies the budget-controlled
Euclidean restart with the original velocity at every point throughout the
common lifespan. The length uses the initial physical Fourierman slice. -/
theorem fourierman_euclidean_restart_of_derivatives [NeZero d] (v : FouriermanEuclideanFront d ν b)
    (hν : 0 < ν) (hb : 0 ≤ b) (R : ℕ → ℝ → X → V) (hbase : R 0 = v.velocity)
    (hR : ∀ n s, MemLp (R n s) 2 volume)
    (hstep : ∀ n < d+1, ∀ s ∈ Set.Icc 0 b, FouriermanEuclideanResolventStep (R n s) (R (n+1) s))
    (htop : ContinuousOn (fun s => (hR (d+1) s).toLp _) (Set.Icc 0 b)) :
    let f := (𝓕 (velocityL2 v 0) : H)
    let Q := ∫ ξ : X, ‖ξ‖ ^ (d-1) * ‖f ξ‖ ^ 2
    let M := fouriermanSliceSize ((d : ℝ) * volume.real (Metric.ball (0 : X) 1)) ν Q
    let h := fouriermanRestartTime ν M
    Integrable (fun ξ : X => ‖ξ‖ ^ (d-1) * ‖f ξ‖ ^ 2) ∧
    ∃ G U : FouriermanPath h A, ‖G‖ ≤ M ∧ ‖U‖ ≤ 2*M ∧
      (∀ t : Set.Ioc (0 : ℝ) h, ⇑(G t) =ᵐ[volume] fun ξ => t.val ^ (1/4:ℝ) •
        (Real.exp (-(ν * t * ‖wave ξ‖ ^ 2)) • f ξ)) ∧
      U = G - fouriermanPathDuhamel (h := h) (volume : Measure X) (wave (d := d)) wave_measurable hν
        (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le U U ∧
      ∀ t ∈ Set.Ioc 0 (min b h), 𝓕⁻ (⇑(fouriermanUnweight U t : A)) = v.velocity t ∧
        ∀ x : X, ‖v.velocity t x‖ ≤ t ^ (-(1/4:ℝ)) * (2*M) := by
  obtain ⟨⟨F, hc, hF⟩, hQ⟩ := fourierman_euclidean_amplitude_of_derivatives hb R hR hstep htop
  have he (s : ℝ) : (hR 0 s).toLp _ = velocityL2 v s := by
    apply Lp.ext
    exact (hR 0 s).coeFn_toLp.trans (((congrFun hbase s) ▸ (v.finiteEnergy s).coeFn_toLp.symm) : R 0 s =ᵐ[volume] ⇑(velocityL2 v s))
  simp_rw [he] at hF hQ
  obtain ⟨G, U, hG, hU, hfree, hfix, heq⟩ := fourierman_euclidean_restart_on_front v hν hb F hc
    (fun s hs => hF s (Set.Ioc_subset_Icc_self hs)) hQ
  exact ⟨hQ, G, U, hG, hU, hfree, hfix, fun t ht => (heq t ht).2⟩

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_euclidean_front_duhamel
#print axioms Mejor.Fourierman.fourierman_euclidean_restart_on_front
#print axioms Mejor.Fourierman.fourierman_euclidean_amplitude_of_derivatives
#print axioms Mejor.Fourierman.fourierman_euclidean_restart_of_derivatives
