import PriorityIdentities.FouriermanPhysicalEvolution

namespace Mejor.Fourierman
open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {G S : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
local notation "V" => EuclideanSpace ℂ (Fin d)
variable (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)

/-- Uniform L¹ bounds at every wave order, for a family of actual Fourier amplitudes. -/
def FouriermanUniformMoments (F : S → G → V) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
    Integrable (fun ξ => ‖wave ξ‖^n * ‖F t ξ‖) μ ∧ ∫ ξ, ‖wave ξ‖^n * ‖F t ξ‖ ∂μ ≤ C

include hw in
private theorem inhomogeneous (F : S → Lp V 1 μ) (H : FouriermanUniformMoments μ wave (fun t ξ => F t ξ)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, Integrable (fun ξ => (1+‖wave ξ‖)^n * ‖F t ξ‖) μ ∧
      ∫ ξ, (1+‖wave ξ‖)^n * ‖F t ξ‖ ∂μ ≤ B := by
  obtain ⟨A,hA,h₀⟩ := H 0
  obtain ⟨B,hB,hₙ⟩ := H n
  let C := (2:ℝ)^(n-1)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C*(A+B),mul_nonneg hc (add_nonneg hA hB),fun t => ?_⟩
  let v := fun ξ => ‖F t ξ‖
  let w := fun ξ => ‖wave ξ‖^n * v ξ
  have iv : Integrable v μ := (L1.integrable_coeFn (F t)).norm
  have iw : Integrable w μ := (hₙ t).1
  have hv : ∫ ξ, v ξ ∂μ ≤ A := by simpa [v] using (h₀ t).2
  have le (ξ : G) : (1+‖wave ξ‖)^n * v ξ ≤ C*(v ξ+w ξ) := by
    have e := mul_le_mul_of_nonneg_right (add_pow_le (zero_le_one' ℝ) (norm_nonneg (wave ξ)) n) (norm_nonneg (F t ξ))
    simpa [C,w,v,add_mul,mul_add,mul_assoc] using e
  have dom : Integrable (fun ξ => C*(v ξ+w ξ)) μ := (iv.add iw).const_mul C
  have integ : Integrable (fun ξ => (1+‖wave ξ‖)^n * v ξ) μ := by
    apply dom.mono' (((measurable_const.add hw.norm).pow_const n).aestronglyMeasurable.mul (Lp.memLp (F t)).1.norm)
    exact .of_forall fun ξ => by
      change ‖(1+‖wave ξ‖)^n*v ξ‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) n) (norm_nonneg _))]
      exact le ξ
  refine ⟨integ,(integral_mono_ae integ dom (.of_forall le)).trans ?_⟩
  rw [integral_const_mul,integral_add iv iw]
  exact mul_le_mul_of_nonneg_left (add_le_add hv (hₙ t).2) hc

include hw in
private theorem bareMoments (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (F : S → Lp V 1 μ) (H : FouriermanUniformMoments μ wave (fun t ξ => F t ξ)) :
    FouriermanUniformMoments μ wave (fun t => fouriermanBareConvection μ wave (F t) (F t)) := by
  intro n
  obtain ⟨B,hB,inp⟩ := inhomogeneous μ wave hw F H (n+1)
  refine ⟨B*B,mul_nonneg hB hB,fun t => ?_⟩
  have kernel (x y : G) : ‖wave x‖^n*‖wave x‖ ≤ (1+‖wave y‖)^(n+1)*(1+‖wave (x-y)‖)^(n+1) := by
    rw [←pow_succ,←mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    nlinarith only [hsub x y,mul_nonneg (norm_nonneg (wave y)) (norm_nonneg (wave (x-y)))]
  have e := fourierman_bare_weight_estimate μ wave hw (fun x => ‖wave x‖^n) (fun x => (1+‖wave x‖)^(n+1))
    (hw.norm.pow_const n) (fun x => pow_nonneg (norm_nonneg _) n) kernel (F t) (F t) (inp t).1 (inp t).1
  exact ⟨e.1,e.2.trans (mul_le_mul (inp t).2 (inp t).2 (integral_nonneg fun x => by positivity) hB)⟩

private def projected (ν : ℝ) (f : Lp V 1 μ) (ξ : G) : V :=
  (-(ν*‖wave ξ‖^2)) • f ξ - fouriermanBareConvection μ wave f f ξ

include hw in
private theorem projectedMoments (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (ν : ℝ) (F : S → Lp V 1 μ) (H : FouriermanUniformMoments μ wave (fun t ξ => F t ξ)) :
    FouriermanUniformMoments μ wave (fun t => projected μ wave ν (F t)) := by
  intro n
  obtain ⟨B,hB,Hf⟩ := H (n+2)
  obtain ⟨C,hC,Hc⟩ := bareMoments μ wave hw hsub F H n
  refine ⟨|ν| *B+C,add_nonneg (mul_nonneg (abs_nonneg _) hB) hC,fun t => ?_⟩
  let f := fun ξ => ‖wave ξ‖^(n+2) * ‖F t ξ‖
  let c := fun ξ => ‖wave ξ‖^n * ‖fouriermanBareConvection μ wave (F t) (F t) ξ‖
  let v := fun ξ => ‖wave ξ‖^n * ‖projected μ wave ν (F t) ξ‖
  have iv : AEStronglyMeasurable v μ := by
    apply (hw.norm.pow_const n).aestronglyMeasurable.mul
    exact ((((measurable_const.mul (hw.norm.pow_const 2)).neg.aestronglyMeasurable).smul (Lp.memLp (F t)).1).sub
      (fourierman_bare_measurable μ wave hw _ _).aestronglyMeasurable).norm
  have le (ξ : G) : v ξ ≤ |ν| *f ξ+c ξ := by
    have e := mul_le_mul_of_nonneg_left (norm_sub_le ((-(ν*‖wave ξ‖^2)) • F t ξ)
      (fouriermanBareConvection μ wave (F t) (F t) ξ)) (pow_nonneg (norm_nonneg (wave ξ)) n)
    simpa only [v,f,c,projected,norm_smul,norm_neg,norm_mul,Real.norm_eq_abs,abs_pow,abs_norm,
      pow_add,mul_add,mul_assoc,mul_left_comm,mul_comm] using e
  have dom : Integrable (fun ξ => |ν| * f ξ + c ξ) μ := ((Hf t).1.const_mul |ν|).add (Hc t).1
  have integ : Integrable v μ := dom.mono' iv (.of_forall fun ξ => by
    have hv : 0 ≤ v ξ := mul_nonneg (pow_nonneg (norm_nonneg _) n) (norm_nonneg _)
    simpa only [Real.norm_of_nonneg hv] using le ξ)
  refine ⟨integ,(integral_mono_ae integ dom (.of_forall le)).trans ?_⟩
  change (∫ ξ, |ν| * f ξ + c ξ ∂μ) ≤ _
  rw [integral_add (f:=fun ξ => |ν| * f ξ) (g:=c) ((Hf t).1.const_mul |ν|) (Hc t).1,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Hf t).2 (abs_nonneg _)) (Hc t).2

private def cutFunction (N : ℝ) (φ : ℝ → ℝ) (ξ : G) : ℝ :=
  if ‖wave ξ‖ ≤ N then φ ‖wave ξ‖ else 0

include hw in
private theorem cutBound (N : ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    MemLp (cutFunction wave N φ) ∞ μ := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=N)).exists_bound_of_continuousOn hφ.continuousOn
  apply memLp_top_of_bound ((Measurable.ite (measurableSet_le hw.norm measurable_const)
    (hφ.measurable.comp hw.norm) measurable_const).aestronglyMeasurable) (max B 0)
  exact .of_forall fun ξ => by
    change ‖if ‖wave ξ‖ ≤ N then φ ‖wave ξ‖ else 0‖ ≤ _
    split
    · exact (hB _ ⟨norm_nonneg _,by assumption⟩).trans (le_max_left _ _)
    · simpa using le_max_right B 0

private def cut (N : ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) : Lp V 1 μ →L[ℝ] Lp V 1 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).holderL μ ∞ 1 1
    ((cutBound μ wave hw N φ hφ).toLp _)

private theorem cut_ae (N : ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) (F : Lp V 1 μ) :
    ⇑(cut μ wave hw N φ hφ F) =ᵐ[μ] fun ξ => cutFunction wave N φ ξ • F ξ := by
  let L : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  let m := (cutBound μ wave hw N φ hφ).toLp _
  filter_upwards [L.coeFn_holder (r:=1) m F,(cutBound μ wave hw N φ hφ).coeFn_toLp] with ξ he hv
  change L.holder 1 m F ξ = _
  rw [he,hv]; rfl

include hw in
private theorem truncated [TopologicalSpace S] (ν : ℝ) (F : S → Lp V 1 μ) (hc : Continuous F)
    (n : ℕ) (N : ℝ) : ∃ Z : S → Lp V 1 μ, Continuous Z ∧ ∀ t,
      ⇑(Z t) =ᵐ[μ] fun ξ => if ‖wave ξ‖ ≤ N then ‖wave ξ‖^n • projected μ wave ν (F t) ξ else 0 := by
  let a := fun r : ℝ => r^n * (-(ν*r^2))
  let b := fun r : ℝ => r^n * Real.exp (r^2)
  have ca : Continuous a := by dsimp [a]; fun_prop
  have cb : Continuous b := by dsimp [b]; fun_prop
  let L := fouriermanHeatL1Bilinear μ wave hw 1 zero_lt_one
  have cl : Continuous (fun t => L (F t) (F t)) := (L.continuous.comp hc).clm_apply hc
  refine ⟨fun t => cut μ wave hw N a ca (F t) - cut μ wave hw N b cb (L (F t) (F t)),
    ((cut μ wave hw N a ca).continuous.comp hc).sub ((cut μ wave hw N b cb).continuous.comp cl),?_⟩
  intro t
  have hl : ⇑(L (F t) (F t)) =ᵐ[μ] fun ξ => Real.exp (-(‖wave ξ‖^2)) •
      fouriermanBareConvection μ wave (F t) (F t) ξ := by
    filter_upwards [fourierman_heatL1Bilinear_ae μ wave hw 1 zero_lt_one (F t) (F t)] with ξ hh
    rw [hh,fouriermanProjectedHeatConvolution,integral_smul]
    simp [fouriermanBareConvection]
  filter_upwards [Lp.coeFn_sub (cut μ wave hw N a ca (F t)) (cut μ wave hw N b cb (L (F t) (F t))),
    cut_ae μ wave hw N a ca (F t),cut_ae μ wave hw N b cb (L (F t) (F t)),hl] with ξ hr ha hb he
  rw [hr,Pi.sub_apply,ha,hb,he]
  by_cases small : ‖wave ξ‖ ≤ N
  · simp only [cutFunction,small,if_true,a,b,projected,smul_sub,smul_smul,mul_assoc,←Real.exp_add,
      add_neg_cancel,Real.exp_zero,mul_one]
  · simp [cutFunction,small]

include hw in
private theorem projected_measurable (ν : ℝ) (F : Lp V 1 μ) :
    AEStronglyMeasurable (projected μ wave ν F) μ := by
  exact ((measurable_const.mul (hw.norm.pow_const 2)).neg.aestronglyMeasurable.smul (Lp.memLp F).1).sub
    (fourierman_bare_measurable μ wave hw _ _).aestronglyMeasurable

include hw in
/-- All polynomial Fourier weights of the complete conservative momentum rate
form continuous, uniformly bounded L¹ curves whenever the velocity is continuous
in L¹ and its higher physical moments are bounded uniformly in time. -/
theorem fourierman_weighted_momentum_rate [TopologicalSpace S]
    (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖) (ν : ℝ) (F : S → Lp V 1 μ)
    (hc : Continuous F) (H : FouriermanUniformMoments μ wave (fun t ξ => F t ξ)) (n : ℕ) :
    ∃ (R : S → Lp V 1 μ) (C : ℝ), Continuous R ∧ ∀ t, ‖R t‖ ≤ C ∧
      ⇑(R t) =ᵐ[μ] fun ξ => ‖wave ξ‖^n • fouriermanMomentumRate μ wave ν (F t) ξ := by
  let A := fun t => projected μ wave ν (F t)
  have mom := projectedMoments μ wave hw hsub ν F H
  obtain ⟨C,_,bound⟩ := mom n
  obtain ⟨B,hB,tail⟩ := mom (n+1)
  have integ (t : S) : Integrable (fun ξ => ‖wave ξ‖^n • A t ξ) μ := by
    apply (bound t).1.mono' ((hw.norm.pow_const n).aestronglyMeasurable.smul (projected_measurable μ wave hw ν _))
    exact .of_forall fun ξ => by
      change ‖‖wave ξ‖^n • A t ξ‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  let R := fun t => (integ t).toL1 _
  have re (t : S) : ⇑(R t) =ᵐ[μ] fun ξ => ‖wave ξ‖^n • A t ξ := (integ t).coeFn_toL1
  refine ⟨R,C,?_,fun t => ⟨?_,?_⟩⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let N := 4*(B+1)/ε
    have hN : 0 < N := by dsimp [N]; positivity
    obtain ⟨Z,cz,ze⟩ := truncated μ wave hw ν F hc n N
    have err (s : S) : ‖Z s-R s‖ ≤ ε/4 := by
      have dom := (tail s).1.const_mul N⁻¹
      rw [L1.norm_eq_integral_norm]
      apply (integral_mono_ae (L1.integrable_coeFn (Z s-R s)).norm dom ?_).trans
      · rw [integral_const_mul]
        apply (mul_le_mul_of_nonneg_left (tail s).2 (inv_nonneg.mpr hN.le)).trans
        dsimp only [N]
        rw [inv_div]
        have pos : 0 < 4*(B+1) := by positivity
        rw [div_mul_eq_mul_div,div_le_div_iff₀ pos (by norm_num)]
        nlinarith only [hε]
      · filter_upwards [Lp.coeFn_sub (Z s) (R s),ze s,re s] with ξ he hz hr
        rw [he,Pi.sub_apply,hz,hr]
        change ‖(if ‖wave ξ‖ ≤ N then ‖wave ξ‖^n • A s ξ else 0) - ‖wave ξ‖^n • A s ξ‖ ≤ N⁻¹*(‖wave ξ‖^(n+1)*‖A s ξ‖)
        by_cases small : ‖wave ξ‖ ≤ N
        · simp only [if_pos small,sub_self,norm_zero]; positivity
        · simp only [if_neg small,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),pow_succ]
          have k := mul_le_mul_of_nonneg_left (le_of_not_ge small) (inv_nonneg.mpr hN.le)
          rw [inv_mul_cancel₀ hN.ne'] at k
          nlinarith only [mul_le_mul_of_nonneg_right k (mul_nonneg (pow_nonneg (norm_nonneg (wave ξ)) n) (norm_nonneg (A s ξ)))]
    have near := Metric.tendsto_nhds.mp (cz.continuousAt (x:=t)).tendsto (ε/2) (by positivity)
    filter_upwards [near] with s hs
    have d₁ := dist_triangle (R s) (Z s) (R t)
    have d₂ := dist_triangle (Z s) (Z t) (R t)
    rw [dist_comm (R s) (Z s)] at d₁
    simp only [dist_eq_norm] at d₁ d₂ hs ⊢
    linarith only [d₁,d₂,hs,err s,err t]
  · rw [L1.norm_eq_integral_norm]
    apply (integral_congr_ae ?_).trans_le (bound t).2
    filter_upwards [re t] with ξ he
    rw [he,norm_smul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  · filter_upwards [re t,fourierman_bare_pressure_split μ wave hw (F t)] with ξ he hs
    rw [he]; change _ • (_ - fouriermanBareConvection μ wave (F t) (F t) ξ) = _
    rw [hs]; rfl

#print axioms fourierman_weighted_momentum_rate
end
end Mejor.Fourierman
