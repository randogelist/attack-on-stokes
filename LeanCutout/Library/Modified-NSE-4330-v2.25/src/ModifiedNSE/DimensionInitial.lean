import ModifiedNSE.InitialEnergy
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Fourier decay of actual smooth periodic data in arbitrary finite dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ModifiedNSE.DimensionInitial
noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

variable {d : ℕ}

private abbrev X (d : ℕ) := Fin d → ℝ
private abbrev cube (d : ℕ) := Icc (0 : X d) (fun _ => (1 : ℝ))

private def quotient (x : X d) : Periodic.Torus d := fun j => (x j : UnitAddCircle)

private def PeriodicLift (f : X d → ℂ) : Prop :=
  ∀ x j, f (x + Pi.single j 1) = f x

private theorem quotient_shift (x : X d) (j : Fin d) :
    quotient (x + Pi.single j 1) = quotient x := by
  funext i
  by_cases hi : i = j
  · subst i
    simpa only [quotient, Pi.add_apply, Pi.single_eq_same] using
      (AddCircle.coe_add_period (1 : ℝ) (x j))
  · simp [quotient, Pi.single_eq_of_ne hi]

private def symbol (j : Fin d) (k : Mode d) : ℂ :=
  ((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * Complex.I

private def phase (k : Mode d) : X d →L[ℝ] ℂ :=
  ∑ j : Fin d, symbol j k • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))

private theorem phase_single (k : Mode d) (j : Fin d) :
    phase k (Pi.single j 1) = symbol j k := by
  simp [phase, Pi.single_apply, apply_ite, mul_ite]

private def character (k : Mode d) (x : X d) := Complex.exp (phase k x)

private theorem character_torus (k : Mode d) (x : X d) :
    character k x = UnitAddTorus.mFourier k (quotient x) := by
  change Complex.exp (phase k x) = ∏ j : Fin d, fourier (k j) (x j : UnitAddCircle)
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum, phase,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [symbol, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring

private theorem character_norm (k : Mode d) (x : X d) : ‖character k x‖ = 1 := by
  rw [character_torus]
  change ‖∏ j : Fin d, fourier (k j) (x j : UnitAddCircle)‖ = 1
  simp only [norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private def partialD (j : Fin d) (f : X d → ℂ) (x : X d) :=
  fderiv ℝ f x (Pi.single j 1)

private theorem partial_smooth (j : Fin d) {f : X d → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialD j f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private theorem partial_periodic (j : Fin d) {f : X d → ℂ} (hp : PeriodicLift f) :
    PeriodicLift (partialD j f) := by
  intro x i
  have heq : (fun y => f (y + Pi.single i 1)) = f := funext (fun y => hp y i)
  have h := congrArg (fun g : X d → ℂ => fderiv ℝ g x) heq
  have hh : fderiv ℝ f (x + Pi.single i 1) = fderiv ℝ f x := by
    simpa only [fderiv_comp_add_right] using h
  exact congrArg (fun L : X d →L[ℝ] ℂ => L (Pi.single j 1)) hh

private theorem divergence_zero {n : ℕ} (f : Fin (n + 1) → X (n + 1) → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hp : ∀ i x, f i (x + Pi.single i 1) = f i x) :
    (∫ x in cube (n + 1), ∑ i : Fin (n + 1), fderiv ℝ (f i) x (Pi.single i 1)) = 0 := by
  have hcont : Continuous (fun x : X (n + 1) =>
      ∑ i : Fin (n + 1), fderiv ℝ (f i) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ =>
      ((hf i).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable'
    (0 : X (n + 1)) (fun _ => (1 : ℝ)) (by intro i; norm_num)
    f (fun i => fderiv ℝ (f i)) ∅ Set.countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun x _ i => ((hf i).differentiable (by simp) x).hasFDerivAt)
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)
  apply hdiv.trans
  apply Finset.sum_eq_zero
  intro i _
  have he : (fun x : X n => f i (i.insertNth 1 x)) =
      (fun x => f i (i.insertNth 0 x)) := by
    funext x
    have hshift : i.insertNth (α := fun _ : Fin (n + 1) => ℝ) 1 x =
        i.insertNth 0 x + Pi.single i 1 := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
      · simp
      · simp [Fin.succAbove_ne]
    rw [hshift, hp]
  rw [he]
  simp only [Pi.zero_apply, sub_self]

private theorem integral_partial_zero (j : Fin d) {f : X d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : PeriodicLift f) : (∫ x in cube d, partialD j f x) = 0 := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    let F : Fin (n + 1) → X (n + 1) → ℂ := fun i =>
      if i = j then f else (fun _ : X (n + 1) => (0 : ℂ))
    have hs (i : Fin (n + 1)) : ContDiff ℝ ∞ (F i) := by
      by_cases hij : i = j
      · simpa only [F, if_pos hij] using hf
      · simpa only [F, if_neg hij] using (contDiff_const : ContDiff ℝ ∞ (fun _ : X (n + 1) => (0 : ℂ)))
    have ht (i : Fin (n + 1)) (x : X (n + 1)) : F i (x + Pi.single i 1) = F i x := by
      by_cases hij : i = j
      · simpa only [F, if_pos hij] using hp x i
      · simp [F, hij]
    have he (x : X (n + 1)) :
        (∑ i : Fin (n + 1), fderiv ℝ (F i) x (Pi.single i 1)) = partialD j f x := by
      rw [Finset.sum_eq_single j]
      · simp [F, partialD]
      · intro i _ hij
        simp [F, hij]
      · simp
    simpa only [he] using divergence_zero F hs ht

private def cubeCoeff (f : X d → ℂ) (k : Mode d) :=
  ∫ x in cube d, character (-k) x * f x

private theorem cubeCoeff_eq (f : Periodic.Torus d → ℂ) (k : Mode d) :
    UnitAddTorus.mFourierCoeff f k = cubeCoeff (fun x => f (quotient x)) k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k (0 : X d)]
  have hset : {x : X d | ∀ i, x i ∈ Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin d => Ioc (0 : ℝ) 1) := by ext x; simp
  simp only [Pi.zero_apply, zero_add, hset, smul_eq_mul]
  let H : X d → ℂ := fun x => UnitAddTorus.mFourier (-k) (quotient x) * f (quotient x)
  have hAE : (Set.univ.pi (fun _ : Fin d => Ioc (0 : ℝ) 1)) =ᵐ[(volume : Measure (X d))] cube d := by
    change (Set.univ.pi (fun _ : Fin d => Ioc (0 : ℝ) 1)) =ᵐ[Measure.pi
      (fun _ : Fin d => (volume : Measure ℝ))] Icc (fun _ : Fin d => (0 : ℝ)) (fun _ => (1 : ℝ))
    exact Measure.univ_pi_Ioc_ae_eq_Icc
      (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ : Fin d => (0 : ℝ)) (g := fun _ : Fin d => (1 : ℝ))
  change (∫ x in Set.univ.pi (fun _ : Fin d => Ioc (0 : ℝ) 1), H x) = _
  calc
    _ = ∫ x in cube d, H x := setIntegral_congr_set (f := H) hAE
    _ = _ := by simp only [cubeCoeff, H, character_torus]

private theorem cubeCoeff_partial (j : Fin d) {f : X d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : PeriodicLift f) (k : Mode d) :
    cubeCoeff (partialD j f) k = symbol j k * cubeCoeff f k := by
  let c := character (-k)
  have hcs : ContDiff ℝ ∞ c := (phase (-k)).contDiff.cexp
  have hcf : ContDiff ℝ ∞ (fun x => c x * f x) := hcs.mul hf
  have hper : PeriodicLift (fun x => c x * f x) := by
    intro x l
    change character (-k) (x + Pi.single l 1) * f (x + Pi.single l 1) = character (-k) x * f x
    rw [character_torus, quotient_shift, ← character_torus, hp]
  have hcD (x : X d) : HasFDerivAt c (c x • phase (-k)) x := (phase (-k)).hasFDerivAt.cexp
  have hsym : symbol j (-k) = -symbol j k := by
    simp only [symbol, Pi.neg_apply, Int.cast_neg, mul_neg, Complex.ofReal_neg, neg_mul]
  have hd (x : X d) : partialD j (fun y => c y * f y) x =
      c x * partialD j f x - symbol j k * (c x * f x) := by
    have h : HasFDerivAt (fun y => c y * f y)
        (c x • fderiv ℝ f x + f x • (c x • phase (-k))) x := by
      simpa only [Pi.mul_def] using (hcD x).mul ((hf.differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (fun y => c y * f y) x (Pi.single j 1) = _
    rw [h.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      phase_single, hsym, partialD]
    ring
  have hz := integral_partial_zero j hcf hper
  simp_rw [hd] at hz
  have hi : IntegrableOn (fun x : X d => c x * partialD j f x) (cube d) volume :=
    (hcs.mul (partial_smooth j hf)).continuous.continuousOn.integrableOn_compact
      (μ := (volume : Measure (X d))) isCompact_Icc
  have hj : IntegrableOn (fun x : X d => c x * f x) (cube d) volume :=
    hcf.continuous.continuousOn.integrableOn_compact
      (μ := (volume : Measure (X d))) isCompact_Icc
  have hsplit : (∫ x in cube d, c x * partialD j f x - symbol j k * (c x * f x)) =
      (∫ x in cube d, c x * partialD j f x) - (∫ x in cube d, symbol j k * (c x * f x)) :=
    integral_sub hi (hj.const_mul (symbol j k))
  have hconstant : (∫ x in cube d, symbol j k * (c x * f x)) =
      symbol j k * (∫ x in cube d, c x * f x) :=
    integral_const_mul (μ := volume.restrict (cube d)) (symbol j k) (fun x => c x * f x)
  exact (sub_eq_zero.mp (hsplit.symm.trans hz)).trans hconstant

private def iter (j : Fin d) : ℕ → (X d → ℂ) → X d → ℂ
  | 0, f => f
  | m + 1, f => partialD j (iter j m f)

private theorem iter_smooth (j : Fin d) (m : ℕ) {f : X d → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iter j m f) := by
  induction m with
  | zero => exact hf
  | succ m h => exact partial_smooth j h

private theorem iter_periodic (j : Fin d) (m : ℕ) {f : X d → ℂ} (hp : PeriodicLift f) :
    PeriodicLift (iter j m f) := by
  induction m with
  | zero => exact hp
  | succ m h => exact partial_periodic j h

private theorem iter_coeff (j : Fin d) (m : ℕ) {f : X d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : PeriodicLift f) (k : Mode d) :
    cubeCoeff (iter j m f) k = symbol j k ^ m * cubeCoeff f k := by
  induction m with
  | zero => simp [iter]
  | succ m h =>
    rw [iter, cubeCoeff_partial j (iter_smooth j m hf) (iter_periodic j m hp) k, h, pow_succ]
    ring

private theorem norm_cubeCoeff_le (f : X d → ℂ) (k : Mode d) :
    ‖cubeCoeff f k‖ ≤ ∫ x in cube d, ‖f x‖ := by
  calc
    _ ≤ ∫ x in cube d, ‖character (-k) x * f x‖ := norm_integral_le_integral_norm _
    _ = _ := by simp only [norm_mul, character_norm, one_mul]

/-- Integration by parts in each torus coordinate yields simultaneous bounds
of every polynomial order using the actual scalar Fourier coefficients. -/
theorem scalar_coefficient_power_bound (f : Periodic.Torus d → ℂ)
    (hf : ContDiff ℝ ∞ (fun x : Fin d → ℝ => f (fun j => (x j : UnitAddCircle))))
    (m : ℕ) : ∃ C : ℝ, ∀ k : Mode d, (1 + ∑ j : Fin d, |(k j : ℝ)| ^ m) *
      ‖UnitAddTorus.mFourierCoeff f k‖ ≤ C := by
  let g : X d → ℂ := fun x => f (quotient x)
  have hs : ContDiff ℝ ∞ g := hf
  have hp : PeriodicLift g := fun x j => congrArg f (quotient_shift x j)
  refine ⟨(∫ x in cube d, ‖g x‖) + ∑ j : Fin d, ∫ x in cube d, ‖iter j m g x‖, ?_⟩
  intro k
  rw [cubeCoeff_eq]
  change (1 + ∑ j : Fin d, |(k j : ℝ)| ^ m) * ‖cubeCoeff g k‖ ≤ _
  rw [add_mul, one_mul, Finset.sum_mul]
  apply add_le_add (norm_cubeCoeff_le g k) (Finset.sum_le_sum ?_)
  intro j _
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hw : |(k j : ℝ)| ≤ ‖symbol j k‖ := by
    rw [symbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (abs_nonneg (k j : ℝ))
  calc
    _ ≤ ‖symbol j k ^ m * cubeCoeff g k‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw _) (norm_nonneg _)
    _ = ‖cubeCoeff (iter j m g) k‖ := congrArg norm (iter_coeff j m hs hp k).symm
    _ ≤ _ := norm_cubeCoeff_le _ _

/-- All derivatives of the smooth physical lift give polynomial Fourier decay
for each component of the actual datum, in every finite dimension. -/
theorem physical_coefficient_power_bound (a : Physical.Field d) (ha : Periodic.Admissible a)
    (m : ℕ) (i : Fin d) : ∃ C : ℝ, ∀ k : Mode d,
      (1 + ∑ j : Fin d, |(k j : ℝ)| ^ m) * ‖Physical.coeff a k i‖ ≤ C := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have hc := Complex.ofRealCLM.contDiff.comp
    ((EuclideanSpace.proj i : Periodic.Space d →L[ℝ] ℝ).contDiff.comp (ha.1.comp e.contDiff))
  exact scalar_coefficient_power_bound (fun x : Periodic.Torus d => ((a x i : ℝ) : ℂ)) hc m

private theorem physical_partial (f : Periodic.Torus d → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : X d => f (quotient x))) (j : Fin d) (x : X d) :
    partialD j (fun z : X d => ((f (quotient z) : ℝ) : ℂ)) x =
      (Periodic.coordinateDerivative f j (quotient x) : ℂ) := by
  let g : X d → ℝ := fun z => f (quotient z)
  let v : X d := Pi.single j 1
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg : HasFDerivAt g (fderiv ℝ g x) x := (hf.differentiable (by simp) x).hasFDerivAt
  have hpath := hg.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hquot (r : ℝ) : quotient (x + r • v) =
      Function.update (quotient x) j (quotient x j + (r : UnitAddCircle)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [v, quotient, AddCircle.coe_add]
    · simp [v, quotient, Pi.single_eq_of_ne hi, Function.update_of_ne hi]
  have hr : Periodic.coordinateDerivative f j (quotient x) = fderiv ℝ g x v := by
    change deriv (fun r : ℝ => f (Function.update (quotient x) j (quotient x j + (r : UnitAddCircle)))) 0 = _
    simp_rw [← hquot]
    exact hpath.deriv
  rw [hr]
  change fderiv ℝ (fun z => ((g z : ℝ) : ℂ)) x v = _
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hg
  exact congrArg (fun L : X d →L[ℝ] ℂ => L v) hc.fderiv

/-- The Fourier transform of the actual quotient coordinate derivative is
multiplication by the corresponding angular frequency times the imaginary unit. -/
theorem coefficient_coordinateDerivative (f : Periodic.Torus d → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : Fin d → ℝ => f (fun j => (x j : UnitAddCircle))))
    (j : Fin d) (k : Mode d) :
    UnitAddTorus.mFourierCoeff (fun z => (Periodic.coordinateDerivative f j z : ℂ)) k =
      (((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * Complex.I) *
        UnitAddTorus.mFourierCoeff (fun z => (f z : ℂ)) k := by
  let g : X d → ℂ := fun x => ((f (quotient x) : ℝ) : ℂ)
  have hs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hp : PeriodicLift g := fun x l => congrArg (fun z => ((f z : ℝ) : ℂ)) (quotient_shift x l)
  have he : (fun x : X d => (Periodic.coordinateDerivative f j (quotient x) : ℂ)) = partialD j g :=
    funext (fun x => (physical_partial f hf j x).symm)
  calc
    _ = cubeCoeff (fun x => (Periodic.coordinateDerivative f j (quotient x) : ℂ)) k :=
      cubeCoeff_eq _ _
    _ = symbol j k * cubeCoeff g k := by
      rw [he]
      exact cubeCoeff_partial j hs hp k
    _ = _ := congrArg (fun z => symbol j k * z) (cubeCoeff_eq (fun z => (f z : ℂ)) k).symm

/-- Physical divergence freedom implies the spectral solenoidal constraint
on every mode of the actual initial field. -/
theorem physical_coeff_solenoidal (a : Physical.Field d) (ha : Periodic.Admissible a)
    (k : Mode d) : (∑ j : Fin d, (k j : ℂ) * Physical.coeff a k j) = 0 := by
  let f (j : Fin d) (z : Periodic.Torus d) : ℝ := a z j
  let g (j : Fin d) (x : X d) : ℂ := ((f j (quotient x) : ℝ) : ℂ)
  let C : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have hs (j : Fin d) : ContDiff ℝ ∞ (fun x : X d => f j (quotient x)) :=
    (EuclideanSpace.proj j : Periodic.Space d →L[ℝ] ℝ).contDiff.comp (ha.1.comp e.contDiff)
  have hg (j : Fin d) : ContDiff ℝ ∞ (g j) := Complex.ofRealCLM.contDiff.comp (hs j)
  have hp (j : Fin d) : PeriodicLift (g j) := fun x l =>
    congrArg (fun z => ((f j z : ℝ) : ℂ)) (quotient_shift x l)
  have hz (x : X d) : (∑ j : Fin d, partialD j (g j) x) = 0 := by
    calc
      _ = ∑ j : Fin d, (Periodic.coordinateDerivative (f j) j (quotient x) : ℂ) :=
        Finset.sum_congr rfl (fun j _ => physical_partial (f j) (hs j) j x)
      _ = ((Periodic.divergence a (quotient x) : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
      _ = 0 := by rw [ha.2.1, Complex.ofReal_zero]
  have hcs : ContDiff ℝ ∞ (character (-k)) := (phase (-k)).contDiff.cexp
  have hzero : (∑ j : Fin d, cubeCoeff (partialD j (g j)) k) = 0 := by
    unfold cubeCoeff
    rw [← integral_finsetSum Finset.univ (fun j _ =>
      (hcs.mul (partial_smooth j (hg j))).continuous.continuousOn.integrableOn_compact isCompact_Icc)]
    simp only [← Finset.mul_sum, hz, mul_zero, integral_zero]
  have hscale (j : Fin d) :
      cubeCoeff (partialD j (g j)) k = C * ((k j : ℂ) * Physical.coeff a k j) := by
    have hco : Physical.coeff a k j = cubeCoeff (g j) k :=
      cubeCoeff_eq (fun z : Periodic.Torus d => ((a z j : ℝ) : ℂ)) k
    rw [cubeCoeff_partial j (hg j) (hp j) k, hco]
    simp only [symbol, C, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    ring
  simp_rw [hscale] at hzero
  rw [← Finset.mul_sum] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hC

end
end ModifiedNSE.DimensionInitial
