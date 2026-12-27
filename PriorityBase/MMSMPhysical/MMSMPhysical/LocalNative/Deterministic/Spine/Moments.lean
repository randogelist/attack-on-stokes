import MMSMPhysical.LocalNative.Deterministic.Spine.OutputBase

/-!
D04, whole-space output. Recover the unweighted Fourier coefficients
away from the null origin. The m-th angular moment is bounded by the
square of the order-m Bessel norm, with constant one. At m = 0 the
angular dilation and L² Fourier isometry give the kinetic integral.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ}

namespace AngularMoment

def raw (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v)
    (k : Euclidean.Space d) : Fiber d :=
  WithLp.toLp 2 (Euclidean.angularFourier v h k)

theorem formula (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v) (m : ℕ) :
    Euclidean.fieldMoment m v =
      ∫⁻ k, ENNReal.ofReal (‖k‖ ^ m * ‖raw v h k‖ ^ 2) ∂(angular d).μ := by
  classical
  rw [Euclidean.fieldMoment,dif_pos h,Euclidean.spectralMoment]
  change _ = ∫⁻ k, ENNReal.ofReal (‖k‖ ^ m * ‖raw v h k‖ ^ 2)
    ∂(ENNReal.ofReal (Euclidean.inverseVolumeFactor d) • volume)
  rw [lintegral_smul_measure,smul_eq_mul]
  congr 1
  apply lintegral_congr
  intro k
  rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _),EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rfl

theorem recover (hd : 2 ≤ d) (x : (angular d).X)
    (h : Euclidean.FiniteSlice (wholeVelocity x))
    (ha : ∀ᵐ k ∂(angular d).μ, angularCoeff (wholeVelocity x) h k =
      ratio (angular d) k • x.val k) :
    raw (wholeVelocity x) h =ᵐ[(angular d).μ] coefficients (angular d) x := by
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hn : ∀ᵐ k ∂(angular d).μ, k ≠ 0 :=
    Measure.ae_smul_measure ((volume : Measure (Euclidean.Space d)).ae_ne 0)
      (ENNReal.ofReal (Euclidean.inverseVolumeFactor d))
  filter_upwards [ha,hn] with k hk hne
  let a := Real.sqrt (‖k‖ ^ (d-1))
  let b := Real.sqrt ((angular d).bessel k ^ d)
  have hp : a ≠ 0 := (Real.sqrt_pos.mpr (pow_pos (norm_pos_iff.mpr hne) (d-1))).ne'
  change a • raw (wholeVelocity x) h k = (a / b) • x.val k at hk
  have he := congrArg (fun u : Fiber d => a⁻¹ • u) hk
  change a⁻¹ • (a • raw (wholeVelocity x) h k) = a⁻¹ • ((a / b) • x.val k) at he
  rw [smul_smul,inv_mul_cancel₀ hp,one_smul,smul_smul,div_eq_mul_inv,
    ← mul_assoc,inv_mul_cancel₀ hp,one_mul] at he
  exact he

theorem coeff_le (x : (angular d).X) (k : Euclidean.Space d) :
    ‖coefficients (angular d) x k‖ ≤ ‖x.val k‖ := by
  have hb : 1 ≤ Real.sqrt ((angular d).bessel k ^ d) := by
    have hp : 1 ≤ (angular d).bessel k ^ d := one_le_pow₀ ((angular d).one_le_bessel k)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hp
  rw [coefficients,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hb))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hb)

theorem weight_le (m : ℕ) (k : Euclidean.Space d) :
    ‖k‖ ^ m ≤ ((angular d).bessel k ^ m) ^ 2 := by
  rw [← pow_mul]
  have hr : ‖k‖ ≤ (angular d).bessel k := rho_le_bessel (angular d) k
  exact (pow_le_pow_left₀ (norm_nonneg k) hr m).trans
    (pow_le_pow_right₀ ((angular d).one_le_bessel k) (by omega))

theorem bound (hd : 2 ≤ d) (c : WholeTransform d) (m : ℕ)
    (x : (angular d).X) (hx : x ∈ (angular d).smoothCore) :
    Euclidean.fieldMoment m (wholeVelocity x) ≤ ENNReal.ofReal (‖(angular d).higher m x‖ ^ 2) := by
  obtain ⟨h,_,_,_,ha⟩ := c x hx
  rw [formula (wholeVelocity x) h m, (angular d).mass]
  apply lintegral_mono_ae
  filter_upwards [recover hd x h ha, higher_spec (angular d) hx m] with k hk he
  rw [hk,he,Chart.higherRaw,norm_smul,
    Real.norm_of_nonneg (pow_nonneg ((angular d).bessel_pos k).le _),mul_pow]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (weight_le m k)
    (pow_le_pow_left₀ (norm_nonneg _) (coeff_le x k) 2) (sq_nonneg _) (sq_nonneg _)

/- Angular scaling and componentwise Plancherel, adapted from the
project's FourierMomentBounds argument in the current L² spaces. -/
/-- The angular-frequency dilation contributes the usual volume factor. -/
theorem angular_dilation_lintegral {d : ℕ}
    (f : Euclidean.Space d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ((2 * Real.pi)⁻¹ • x)) =
      ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ x, f x := by
  let r : ℝ := 2 * Real.pi
  have hr : 0 < r := by dsimp [r]; positivity
  have hm : Measurable (fun x : Euclidean.Space d => r⁻¹ • x) :=
    (continuous_id.const_smul r⁻¹).measurable
  change (∫⁻ x, f (r⁻¹ • x)) = ENNReal.ofReal (r ^ d) * ∫⁻ x, f x
  rw [← lintegral_map hf hm, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    lintegral_smul_measure]
  simp [finrank_euclideanSpace, inv_pow, abs_of_nonneg (pow_nonneg hr.le _)]

private theorem lp_lintegral_sq {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (Euclidean.Space d))) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) = ‖f‖ₑ ^ 2 := by
  have he : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),he]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide)) (.of_forall fun _ => sq_nonneg _)).symm

/-- At order zero the angular Fourier moment is the physical squared L2 norm. -/
theorem fieldMoment_zero_eq_energy {d : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) :
    Euclidean.fieldMoment 0 v = ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2) := by
  classical
  let V (i : Fin d) : Lp ℂ 2 (volume : Measure (Euclidean.Space d)) :=
    (hv i).toLp (Euclidean.vectorComponent v i)
  let F (i : Fin d) : Lp ℂ 2 (volume : Measure (Euclidean.Space d)) :=
    (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ) (V i)
  let g (x : Euclidean.Space d) := ∑ i : Fin d, ENNReal.ofReal (‖F i x‖ ^ 2)
  have hg : Measurable g :=
    Finset.measurable_sum _ fun i _ =>
      ((Lp.stronglyMeasurable (F i)).measurable.norm.pow_const 2).ennreal_ofReal
  have hr : 0 < (2 * Real.pi) ^ d := by positivity
  have hscale : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
      ENNReal.ofReal ((2 * Real.pi) ^ d) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne',
      ENNReal.ofReal_one]
  rw [Euclidean.fieldMoment, dif_pos hv]
  simp only [Euclidean.spectralMoment, pow_zero, ENNReal.ofReal_one, one_mul]
  change ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
    (∫⁻ x, g ((2 * Real.pi)⁻¹ • x)) = _
  rw [angular_dilation_lintegral g hg, ← mul_assoc, hscale, one_mul]
  change (∫⁻ x, ∑ i : Fin d, ENNReal.ofReal (‖F i x‖ ^ 2)) = _
  rw [lintegral_finsetSum _ (fun i _ =>
    ((Lp.stronglyMeasurable (F i)).measurable.norm.pow_const 2).ennreal_ofReal)]
  have he (i : Fin d) : (∫⁻ x, ENNReal.ofReal (‖F i x‖ ^ 2)) =
      ∫⁻ x, ENNReal.ofReal (‖Euclidean.vectorComponent v i x‖ ^ 2) := by
    rw [lp_lintegral_sq, show ‖F i‖ₑ = ‖V i‖ₑ from
      (by
        rw [← ofReal_norm, ← ofReal_norm]
        exact congrArg ENNReal.ofReal ((Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ).norm_map (V i))),
      ← lp_lintegral_sq]
    exact lintegral_congr_ae ((hv i).coeFn_toLp.mono fun _ hx => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hx)
  simp_rw [he]
  rw [← lintegral_finsetSum' _ (fun i _ =>
    ((hv i).aestronglyMeasurable.aemeasurable.norm.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr
  intro x
  rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [Euclidean.vectorComponent]

end AngularMoment

theorem whole_moment (hd : 2 ≤ d) (c : WholeTransform d) (m : ℕ) :
    Controlled (angular d) (fun x => Euclidean.fieldMoment m (wholeVelocity x)) := by
  refine ⟨m,1,zero_le_one,?_⟩
  intro x hx
  rw [one_mul]
  exact AngularMoment.bound hd c m x hx

theorem whole_kinetic (hd : 2 ≤ d) (c : WholeTransform d) :
    Controlled (angular d) (fun x => kineticMass (wholeVelocity x)) := by
  refine ⟨0,1,zero_le_one,?_⟩
  intro x hx
  obtain ⟨hv, _⟩ := c x hx
  have henergy : Euclidean.fieldMoment 0 (wholeVelocity x) = kineticMass (wholeVelocity x) :=
    AngularMoment.fieldMoment_zero_eq_energy (wholeVelocity x) hv
  rw [one_mul]
  exact henergy.symm.trans_le (AngularMoment.bound hd c 0 x hx)

end MMSMPhysical.LocalNative.Deterministic
end

