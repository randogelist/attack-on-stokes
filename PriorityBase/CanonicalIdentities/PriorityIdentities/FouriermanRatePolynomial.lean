import PriorityIdentities.FouriermanWeightedRate

namespace Mejor.Fourierman
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
local notation "V" => EuclideanSpace ℂ (Fin d)
local notation "E" => Lp (EuclideanSpace ℂ (Fin d)) 1 μ
variable (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)

/-- The inhomogeneous polynomial Fourier weight used to compare adjacent L¹ levels. -/
def fouriermanOrder (n : ℕ) (ξ : G) : ℝ := (1+‖wave ξ‖)^n

private theorem wpos (n : ℕ) (ξ : G) : 0 < fouriermanOrder wave n ξ := by
  unfold fouriermanOrder; positivity

private theorem wone (n : ℕ) (ξ : G) : 1 ≤ fouriermanOrder wave n ξ :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

include hw in
private theorem wmeas (n : ℕ) : Measurable (fouriermanOrder wave n) :=
  (measurable_const.add hw.norm).pow_const n

private def mult (a : G → ℝ) (ha : MemLp a ∞ μ) : E →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).holderL μ ∞ 1 1 (ha.toLp a)

private theorem mult_ae (a : G → ℝ) (ha : MemLp a ∞ μ) (F : E) :
    ⇑(mult μ a ha F) =ᵐ[μ] fun ξ => a ξ • F ξ := by
  let L : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  filter_upwards [L.coeFn_holder (r:=1) (ha.toLp a) F,ha.coeFn_toLp] with ξ he hv
  change L.holder 1 (ha.toLp a) F ξ = _
  rw [he,hv]; rfl

private theorem mult_injective (a : G → ℝ) (ha : MemLp a ∞ μ) (nz : ∀ ξ, a ξ ≠ 0) :
    Function.Injective (mult (d:=d) μ a ha) := by
  intro u v h
  apply Lp.ext
  filter_upwards [mult_ae μ a ha u,mult_ae μ a ha v] with ξ hu hv
  have e := congrArg (fun z : E => z ξ) h
  rw [hu,hv] at e
  exact (smul_right_injective _ (nz ξ)) e

include hw in
private theorem invWeight (n : ℕ) : MemLp (fun ξ => (fouriermanOrder wave n ξ)⁻¹) ∞ μ := by
  apply memLp_top_of_bound ((wmeas wave hw n).inv.aestronglyMeasurable) 1
  exact .of_forall fun ξ => by
    change ‖(fouriermanOrder wave n ξ)⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (wpos wave n ξ).le)]
    exact inv_le_one_of_one_le₀ (wone wave n ξ)

private def normalize (n : ℕ) : E →L[ℝ] E := mult μ _ (invWeight μ wave hw n)

private theorem normRepresentation (n : ℕ) (u : E) :
    (fun ξ => fouriermanOrder wave n ξ * ‖normalize μ wave hw n u ξ‖) =ᵐ[μ] fun ξ => ‖u ξ‖ := by
  filter_upwards [mult_ae μ _ (invWeight μ wave hw n) u] with ξ h
  change _ * ‖mult μ _ (invWeight μ wave hw n) u ξ‖ = _
  rw [h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (wpos wave n ξ).le),
    ←mul_assoc,mul_inv_cancel₀ (wpos wave n ξ).ne',one_mul]

private theorem bareBound (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (n : ℕ) (u v : E) :
    let N := normalize μ wave hw (n+2)
    let f := fun ξ => fouriermanOrder wave n ξ • fouriermanBareConvection μ wave (N u) (N v) ξ
    Integrable f μ ∧ ∫ ξ, ‖f ξ‖ ∂μ ≤ ‖u‖*‖v‖ := by
  intro N f
  have int (x : E) : Integrable (fun ξ => fouriermanOrder wave (n+2) ξ * ‖N x ξ‖) μ :=
    (L1.integrable_coeFn x).norm.congr (normRepresentation μ wave hw (n+2) x).symm
  have kernel (x y : G) : fouriermanOrder wave n x * ‖wave x‖ ≤
      fouriermanOrder wave (n+2) y * fouriermanOrder wave (n+2) (x-y) := by
    unfold fouriermanOrder
    rw [←mul_pow]
    calc
      _ ≤ (1+‖wave x‖)^(n+1) := by rw [pow_succ]; gcongr; linarith
      _ ≤ (1+‖wave x‖)^(n+2) := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [hsub x y,mul_nonneg (norm_nonneg (wave y)) (norm_nonneg (wave (x-y)))]
  have est := fourierman_bare_weight_estimate μ wave hw (fouriermanOrder wave n) (fouriermanOrder wave (n+2))
    (wmeas wave hw n) (fun ξ => (wpos wave n ξ).le) kernel (N u) (N v) (int u) (int v)
  have he (ξ : G) : ‖f ξ‖ = fouriermanOrder wave n ξ * ‖fouriermanBareConvection μ wave (N u) (N v) ξ‖ := by
    dsimp only [f]; rw [norm_smul,Real.norm_of_nonneg (wpos wave n ξ).le]
  have hi : Integrable f μ := est.1.mono' ((wmeas wave hw n).aestronglyMeasurable.smul
    (fourierman_bare_measurable μ wave hw _ _).aestronglyMeasurable) (.of_forall fun ξ => (he ξ).le)
  refine ⟨hi,(integral_congr_ae (.of_forall he)).le.trans (est.2.trans_eq ?_)⟩
  rw [integral_congr_ae (normRepresentation μ wave hw (n+2) u),integral_congr_ae (normRepresentation μ wave hw (n+2) v),
    ←L1.norm_eq_integral_norm,←L1.norm_eq_integral_norm]

include hw in
private theorem dampBound (n : ℕ) : MemLp (fun ξ => Real.exp (-‖wave ξ‖^2) / fouriermanOrder wave n ξ) ∞ μ := by
  apply memLp_top_of_bound (((hw.norm.pow_const 2).neg.exp.div (wmeas wave hw n)).aestronglyMeasurable) 1
  exact .of_forall fun ξ => by
    change ‖Real.exp (-‖wave ξ‖^2) / fouriermanOrder wave n ξ‖ ≤ 1
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (wpos wave n ξ).le),div_le_one (wpos wave n ξ)]
    exact ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))).trans (wone wave n ξ))

/-- Fourier convection as a bounded bilinear map from level n+2 to level n. The
positive heat multiplier is injective and identifies all four linearity equations. -/
def fouriermanOrderConvection (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖) (n : ℕ) :
    E →L[ℝ] E →L[ℝ] E := by
  let N := normalize μ wave hw (n+2)
  let A (u v : E) := ((bareBound μ wave hw hsub n u v).1).toL1 _
  let D := mult (d:=d) μ _ (dampBound μ wave hw n)
  let L := fouriermanHeatL1Bilinear μ wave hw 1 zero_lt_one
  have di : Function.Injective D := mult_injective μ _ _ (fun ξ => div_ne_zero (Real.exp_ne_zero _) (wpos wave n ξ).ne')
  have de (u v : E) : D (A u v) = L (N u) (N v) := by
    apply Lp.ext
    filter_upwards [mult_ae μ _ (dampBound μ wave hw n) (A u v), (bareBound μ wave hw hsub n u v).1.coeFn_toL1,
      fourierman_heatL1Bilinear_ae μ wave hw 1 zero_lt_one (N u) (N v)] with ξ hd ha hh
    change mult μ _ (dampBound μ wave hw n) (A u v) ξ = _
    rw [hd]; change _ • (A u v ξ) = _
    change A u v ξ = _ at ha
    rw [ha,hh,fouriermanProjectedHeatConvolution,integral_smul]
    change (Real.exp (-‖wave ξ‖^2)/fouriermanOrder wave n ξ) •
      (fouriermanOrder wave n ξ • fouriermanBareConvection μ wave (N u) (N v) ξ) = _
    rw [smul_smul,div_mul_cancel₀ _ (wpos wave n ξ).ne']
    simp [fouriermanBareConvection]
  let B : E →ₗ[ℝ] E →ₗ[ℝ] E := LinearMap.mk₂ ℝ A
    (fun u v w => di (by rw [de,D.map_add,de,de,N.map_add,L.map_add,ContinuousLinearMap.add_apply]))
    (fun c u v => di (by rw [de,D.map_smul,de,N.map_smul,L.map_smul_of_tower,ContinuousLinearMap.smul_apply]))
    (fun u v w => di (by rw [de,D.map_add,de,de,N.map_add,(L _).map_add]))
    (fun c u v => di (by rw [de,D.map_smul,de,N.map_smul,(L _).map_smul_of_tower]))
  apply B.mkContinuous₂ 1
  intro u v
  change ‖A u v‖ ≤ _
  rw [one_mul,L1.norm_eq_integral_norm]
  exact (integral_congr_ae ((bareBound μ wave hw hsub n u v).1.coeFn_toL1.fun_comp norm)).le.trans
    (bareBound μ wave hw hsub n u v).2

private theorem convection_ae (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (n : ℕ) (u v : E) : ⇑(fouriermanOrderConvection μ wave hw hsub n u v) =ᵐ[μ] fun ξ =>
      fouriermanOrder wave n ξ • fouriermanBareConvection μ wave
        (normalize μ wave hw (n+2) u) (normalize μ wave hw (n+2) v) ξ :=
  (bareBound μ wave hw hsub n u v).1.coeFn_toL1

include hw in
private theorem viscBound (ν : ℝ) : MemLp (fun ξ => -(ν*‖wave ξ‖^2)/(1+‖wave ξ‖)^2) ∞ μ := by
  apply memLp_top_of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) |ν|
  exact .of_forall fun ξ => by
    change ‖-(ν*‖wave ξ‖^2)/(1+‖wave ξ‖)^2‖ ≤ _
    rw [norm_div,norm_neg,norm_mul,Real.norm_eq_abs ν,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _),div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2) (abs_nonneg _)

/-- The normalized complete momentum map from polynomial weight n+2 to n. -/
def fouriermanOrderRate (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖) (ν : ℝ) (n : ℕ) (u : E) : E :=
  mult μ _ (viscBound μ wave hw ν) u - fouriermanOrderConvection μ wave hw hsub n u u

theorem fourierman_order_rate_smooth (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (ν : ℝ) (n : ℕ) : ContDiff ℝ ∞ (fouriermanOrderRate μ wave hw hsub ν n) := by
  unfold fouriermanOrderRate
  exact (mult μ _ (viscBound μ wave hw ν)).contDiff.sub
    ((fouriermanOrderConvection μ wave hw hsub n).contDiff.clm_apply contDiff_id)

theorem fourierman_order_rate_ae (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (ν : ℝ) (n : ℕ) (F U : E) (hu : ⇑U =ᵐ[μ] fun ξ => fouriermanOrder wave (n+2) ξ • F ξ) :
    ⇑(fouriermanOrderRate μ wave hw hsub ν n U) =ᵐ[μ] fun ξ => fouriermanOrder wave n ξ •
      fouriermanMomentumRate μ wave ν F ξ := by
  have inv : normalize μ wave hw (n+2) U = F := by
    apply Lp.ext
    filter_upwards [mult_ae μ _ (invWeight μ wave hw (n+2)) U,hu] with ξ he hv
    change mult μ _ (invWeight μ wave hw (n+2)) U ξ = _
    rw [he,hv,smul_smul,inv_mul_cancel₀ (wpos wave (n+2) ξ).ne',one_smul]
  have conv := convection_ae μ wave hw hsub n U U
  rw [inv] at conv
  filter_upwards [Lp.coeFn_sub (mult μ _ (viscBound μ wave hw ν) U)
      (fouriermanOrderConvection μ wave hw hsub n U U),mult_ae μ _ (viscBound μ wave hw ν) U,
      hu,conv,fourierman_bare_pressure_split μ wave hw F] with ξ he hv hu hc hp
  change (mult μ _ (viscBound μ wave hw ν) U - fouriermanOrderConvection μ wave hw hsub n U U) ξ = _
  rw [he,Pi.sub_apply,hv,hu,hc,hp,fouriermanMomentumRate,smul_sub,smul_smul,smul_smul]
  congr 2
  unfold fouriermanOrder
  rw [pow_add]
  field_simp [show (1+‖wave ξ‖ : ℝ) ≠ 0 by positivity] <;> ring

include hw in
/-- The physical momentum bootstrap on a time set with unique one-sided derivatives,
including a closed interval and its initial endpoint. -/
theorem fourierman_order_time_smooth_within (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (ν : ℝ) (O : Set ℝ) (ho : UniqueDiffOn ℝ O) (F : ℝ → E) (A : ℕ → ℝ → E)
    (rep : ∀ n t, t ∈ O → ⇑(A n t) =ᵐ[μ] fun ξ => fouriermanOrder wave n ξ • F t ξ)
    (dt : ∀ n t, t ∈ O → ∃ R : E, HasDerivWithinAt (A n) R O t ∧
      ⇑R =ᵐ[μ] fun ξ => fouriermanOrder wave n ξ • fouriermanMomentumRate μ wave ν (F t) ξ) :
    ∀ n, ContDiffOn ℝ ∞ (A n) O := by
  let P := fouriermanOrderRate μ wave hw hsub ν
  have der (n : ℕ) (t : ℝ) (ht : t ∈ O) : HasDerivWithinAt (A n) (P n (A (n+2) t)) O t := by
    obtain ⟨R,hd,hr⟩ := dt n t ht
    exact hd.congr_deriv (Lp.ext (hr.trans (fourierman_order_rate_ae μ wave hw hsub ν n
      (F t) (A (n+2) t) (rep _ t ht)).symm))
  have all (j : ℕ) : ∀ n, ContDiffOn ℝ j (A n) O := by
    induction j with
    | zero =>
      intro n
      exact contDiffOn_zero.mpr (fun t ht => (der n t ht).continuousWithinAt)
    | succ j ih =>
      intro n
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin ho]
      refine ⟨fun t ht => (der n t ht).differentiableWithinAt,by simp,?_⟩
      have cp : ContDiff ℝ j (P n) := (fourierman_order_rate_smooth μ wave hw hsub ν n).of_le (by exact_mod_cast le_top)
      exact (cp.comp_contDiffOn (ih (n+2))).congr (fun t ht => (der n t ht).derivWithin (ho t ht))
  intro n
  exact contDiffOn_infty.mpr (fun j => all j n)

include hw in
/-- An orbit differentiable at every weighted level with its physical momentum rate
is smooth in time in every weighted L¹ space on the open time interval. -/
theorem fourierman_order_time_smooth (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (ν : ℝ) (O : Set ℝ) (ho : IsOpen O) (F : ℝ → E) (A : ℕ → ℝ → E)
    (rep : ∀ n t, t ∈ O → ⇑(A n t) =ᵐ[μ] fun ξ => fouriermanOrder wave n ξ • F t ξ)
    (dt : ∀ n t, t ∈ O → ∃ R : E, HasDerivAt (A n) R t ∧
      ⇑R =ᵐ[μ] fun ξ => fouriermanOrder wave n ξ • fouriermanMomentumRate μ wave ν (F t) ξ) :
    ∀ n, ContDiffOn ℝ ∞ (A n) O :=
  fourierman_order_time_smooth_within μ wave hw hsub ν O ho.uniqueDiffOn F A rep
    (fun n t ht => by
      obtain ⟨R,dr,hr⟩ := dt n t ht
      exact ⟨R,dr.hasDerivWithinAt,hr⟩)

#print axioms fourierman_order_time_smooth

end
end Mejor.Fourierman
