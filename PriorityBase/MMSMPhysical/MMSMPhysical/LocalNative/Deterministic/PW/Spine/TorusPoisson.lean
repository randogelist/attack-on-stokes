import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusDerivative

/-!
A mean-zero scalar with transverse gradient vanishes. The only Fourier
series reconstructed here is the zero series. The lemma does not ask
that a time derivative itself be an admissible periodic field.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW.TorusPoisson
open AttackOnStokes.Bridges.D2_TORUS
variable {d : ℕ}

abbrev point (x : Fin d → ℝ) : Periodic.Torus d := TorusDerivative.point x

def Smooth (f : Periodic.Torus d → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun x : Fin d → ℝ => f (point x))

theorem of_lift {f : Periodic.Torus d → ℝ}
    (h : ContDiff ℝ ∞ (fun x : Periodic.Space d => f (Periodic.quotientPoint x))) :
    Smooth f :=
  h.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff

theorem Smooth.cont {f : Periodic.Torus d → ℝ} (h : Smooth f) :
    Continuous f := by
  apply TorusDerivative.descend
  exact (show ContDiff ℝ ∞ (fun x : Fin d → ℝ => f (point x)) from h).continuous

private theorem along {f : Periodic.Torus d → ℝ} (hf : Smooth f)
    (j : Fin d) (y : Periodic.Torus d) :
    DifferentiableAt ℝ (fun r : ℝ => f (Function.update y j (y j + (r : UnitAddCircle)))) 0 := by
  obtain ⟨x,rfl⟩ := TorusEvaluation.surj y
  let a : Fin d → ℝ := fun i => x i
  let v : Fin d → ℝ := Pi.single j 1
  have hline : ContDiff ℝ ∞ (fun r : ℝ => a + r • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have he (r : ℝ) : point (a + r • v) =
      Function.update (Periodic.quotientPoint x) j (Periodic.quotientPoint x j + (r : UnitAddCircle)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [v, a, point, TorusDerivative.point, Periodic.quotientPoint]
    · simp [v, a, point, TorusDerivative.point, Periodic.quotientPoint,
        Pi.single_eq_of_ne hi, Function.update_of_ne hi]
  simp_rw [← he]
  unfold Smooth at hf
  exact (hf.comp hline).differentiable (by simp) 0

theorem coordinate_sub {f g : Periodic.Torus d → ℝ} (hf : Smooth f) (hg : Smooth g)
    (j : Fin d) (y : Periodic.Torus d) :
    Periodic.coordinateDerivative (f - g) j y =
      Periodic.coordinateDerivative f j y - Periodic.coordinateDerivative g j y :=
  ((along hf j y).hasDerivAt.sub (along hg j y).hasDerivAt).deriv

def coeff (f : Periodic.Torus d → ℝ) (k : Mode d) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x => (f x : ℂ)) k

private theorem zero_mode {f : Periodic.Torus d → ℝ} (hf : Continuous f)
    (hm : (∫ x, f x) = 0) : coeff f 0 = 0 := by
  have hv : (volume : Measure (Periodic.Torus d)) =
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
    rw [hc]
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, (f x : ℂ)) = 0 := by
    change (∫ x, Complex.ofRealCLM (f x)) = 0
    rw [Complex.ofRealCLM.integral_comp_comm hi,hm,map_zero]
  change (∫ x, UnitAddTorus.mFourier (-(0 : Mode d)) x • (f x : ℂ) ∂Measure.pi
    (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = 0
  rw [← hv]
  simpa [UnitAddTorus.mFourier_zero] using he

/-- Smoothness is needed to evaluate a coordinate derivative, but not
to recover a continuous scalar once its Fourier coefficients vanish. -/
theorem zero_of_coeff {f : Periodic.Torus d → ℝ} (hf : Continuous f)
    (hz : ∀ k, coeff f k = 0) : f = 0 := by
  let F : C(Periodic.Torus d, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  have he : UnitAddTorus.mFourierCoeff F = 0 := funext hz
  have hs : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [he]
    exact summable_zero
  funext x
  have h := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs x).tsum_eq
  have h' : (0 : ℂ) = F x := by simpa [he] using h
  exact congrArg Complex.re h'.symm

/-- The factor 2πi can be cancelled in every nonzero frequency.
Dotting the gradient with k provides the second factor ‖k‖². -/
theorem transverse_gradient {f : Periodic.Torus d → ℝ} (hf : Smooth f)
    (hm : (∫ x, f x) = 0)
    (D : Fin d → C(Periodic.Torus d, ℂ))
    (hD : ∀ i x, D i x = (Periodic.coordinateDerivative f i x : ℂ))
    (hs : ∀ k : Mode d, ∑ i, (k i : ℂ) * haarCoefficient k (D i) = 0) :
    f = 0 ∧ ∀ (k : Mode d) (i : Fin d), haarCoefficient k (D i) = 0 := by
  let c := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have mode (k : Mode d) (i : Fin d) :
      haarCoefficient k (D i) = c * coeff f k * (k i : ℂ) := by
    have he := DimensionInitial.coefficient_coordinateDerivative f hf i k
    rw [show (fun x => (Periodic.coordinateDerivative f i x : ℂ)) =
         ⇑(D i) from funext (fun x => (hD i x).symm)] at he
    rw [haarCoefficient_eq,he]
    unfold coeff c
    push_cast
    ring
  have hz (k : Mode d) : coeff f k = 0 := by
    by_cases hk : k = 0
    · subst k
      exact zero_mode hf.cont hm
    have hx : ∃ j, k j ≠ 0 := by
      by_contra! hzero
      exact hk (funext hzero)
    obtain ⟨j,hj⟩ := hx
    have hb : (k j)^2 ≤ latticeSq k :=
      Finset.single_le_sum (fun l _ => sq_nonneg (k l)) (Finset.mem_univ j)
    have ht : 0 < latticeSq k := (sq_pos_of_ne_zero hj).trans_le hb
    have hn : (latticeSq k : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hsq : (latticeSq k : ℂ) = ∑ i : Fin d, (k i : ℂ)^2 := by simp [latticeSq]
    have hmul : c * coeff f k * (latticeSq k : ℂ) = 0 := by
      rw [hsq,Finset.mul_sum]
      apply Eq.trans _ (hs k)
      apply Finset.sum_congr rfl
      intro i _
      rw [mode]
      ring
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hn)).resolve_left hc
  refine ⟨zero_of_coeff hf.cont hz, ?_⟩
  intro k i
  rw [mode,hz,mul_zero,zero_mul]

end MMSMPhysical.LocalNative.Deterministic.PW.TorusPoisson
end
