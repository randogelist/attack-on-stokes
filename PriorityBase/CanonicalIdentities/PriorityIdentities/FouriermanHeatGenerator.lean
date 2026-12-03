import PriorityIdentities.FouriermanSmoothing

namespace Mejor.Fourierman
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

section WeightedContinuity
variable {G E Y Z : Type*} [MeasurableSpace G] (μ : Measure G)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace Z]

/-- A fixed Fourier multiplier with growth bounded by `w` is continuous
along a Wiener path with a locally uniform squared-weight moment. -/
theorem fourierman_multiplier_continuousOn (S : Set Z) (w : G → ℝ)
    (M : G → E →L[ℝ] Y) (hm : ∀ ξ, ‖M ξ‖ ≤ w ξ)
    (F : Z → Lp E 1 μ) (W : Z → Lp Y 1 μ) (hc : ContinuousOn F S)
    (hW : ∀ t ∈ S, ⇑(W t) =ᵐ[μ] fun ξ => M ξ (F t ξ))
    (B : ℝ) (hB : 0 ≤ B)
    (hi : ∀ t ∈ S, Integrable (fun ξ => w ξ ^ 2 * ‖F t ξ‖) μ)
    (hb : ∀ t ∈ S, (∫ ξ, w ξ ^ 2 * ‖F t ξ‖ ∂μ) ≤ B) :
    ContinuousOn W S := by
  have bound (s t : Z) (hs : s ∈ S) (ht : t ∈ S) (N : ℝ) (hN : 0 < N) :
      ‖W t - W s‖ ≤ N * ‖F t - F s‖ + N⁻¹ * (B+B) := by
    let D := F t - F s
    let R := W t - W s
    let q := fun ξ => w ξ ^ 2 * ‖F t ξ‖ + w ξ ^ 2 * ‖F s ξ‖
    have hq : Integrable q μ := (hi t ht).add (hi s hs)
    have hD := (L1.integrable_coeFn D).norm
    have hR := (L1.integrable_coeFn R).norm
    change ‖R‖ ≤ N * ‖D‖ + _
    rw [L1.norm_eq_integral_norm R,L1.norm_eq_integral_norm D]
    have he : ∀ᵐ ξ ∂μ, ‖R ξ‖ ≤ N * ‖D ξ‖ + N⁻¹ * q ξ := by
      filter_upwards [Lp.coeFn_sub (F t) (F s),Lp.coeFn_sub (W t) (W s),hW t ht,hW s hs]
        with ξ hd hr hwt hws
      change R ξ = _ at hr
      change D ξ = _ at hd
      simp only [Pi.sub_apply] at hd hr
      rw [hr,hwt,hws,← map_sub,← hd]
      have h₁ := (M ξ).le_opNorm (D ξ)
      have h₂ : ‖M ξ (D ξ)‖ ≤ w ξ * ‖D ξ‖ := h₁.trans (mul_le_mul_of_nonneg_right (hm ξ) (norm_nonneg _))
      have hq₀ : 0 ≤ q ξ := add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      by_cases small : w ξ ≤ N
      · exact h₂.trans ((mul_le_mul_of_nonneg_right small (norm_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hN.le) hq₀)))
      · have large := le_of_lt (lt_of_not_ge small)
        have hw : w ξ ≤ N⁻¹ * w ξ ^ 2 := by
          rw [← div_eq_inv_mul,le_div_iff₀ hN]
          nlinarith only [mul_le_mul_of_nonneg_left large (hN.le.trans large)]
        have hd' : ‖D ξ‖ ≤ ‖F t ξ‖ + ‖F s ξ‖ := hd ▸ norm_sub_le _ _
        apply h₂.trans
        apply le_add_of_nonneg_of_le (mul_nonneg hN.le (norm_nonneg _))
        calc
          _ ≤ (N⁻¹ * w ξ ^ 2) * (‖F t ξ‖ + ‖F s ξ‖) :=
            mul_le_mul hw hd' (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hN.le) (sq_nonneg _))
          _ = _ := by dsimp [q]; ring
    calc
      _ ≤ ∫ ξ, N * ‖D ξ‖ + N⁻¹ * q ξ ∂μ := integral_mono_ae hR ((hD.const_mul N).add (hq.const_mul _)) he
      _ ≤ _ := by
        rw [integral_add (hD.const_mul N) (hq.const_mul _),integral_const_mul,integral_const_mul]
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
        rw [show (∫ ξ, q ξ ∂μ) = _ from integral_add (hi t ht) (hi s hs)]
        exact add_le_add (hb t ht) (hb s hs)
  intro s hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let N := (2*(B+B)+1)/ε
  have hN : 0 < N := by dsimp [N]; positivity
  have htail : N⁻¹ * (B+B) < ε/2 := by
    rw [← div_eq_inv_mul,div_lt_iff₀ hN]
    dsimp [N]
    field_simp
    linarith
  have ev := Metric.tendsto_nhds.mp (hc s hs) (ε/(2*N)) (by positivity)
  filter_upwards [ev,self_mem_nhdsWithin] with t ht htS
  rw [dist_eq_norm] at ht ⊢
  have hlow : N * ‖F t - F s‖ < ε/2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2*N)).mp ht
    linarith
  exact (bound s t hs htS N hN).trans_lt (by linarith)
end WeightedContinuity

section MildMultipliers
variable {d : ℕ} {G Y : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "V" => EuclideanSpace ℂ (Fin d)

/-- Every polynomially bounded measurable linear Fourier symbol applied to
the same mild velocity gives a time-continuous Wiener amplitude at positive
elapsed times. This includes the heat generator and spatial derivatives. -/
theorem fourierman_mild_multiplier_path (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U)
    (n : ℕ) {C : ℝ} (M : G → V →L[ℝ] Y) (hm : StronglyMeasurable M)
    (bound : ∀ ξ, ‖M ξ‖ ≤ C * fouriermanWienerWeight wave n ξ) :
    ∃ W : ℝ → Lp Y 1 μ, ContinuousOn W (Ioc 0 h) ∧
      ∀ t ∈ Ioc 0 h, ⇑(W t) =ᵐ[μ] fun ξ => M ξ (fouriermanUnweight U t ξ) := by
  let F := fouriermanUnweight U
  let w := fouriermanWienerWeight wave n
  let v := fun t ξ => M ξ (F t ξ)
  have Hv (t : ℝ) (ht : t ∈ Ioc 0 h) : Integrable (v t) μ := by
    obtain ⟨_,_,H⟩ := fourierman_mild_wiener_moments μ wave hw hsub hν hh f A U hfree hfix n ht.1 ht.2
    have hc : Continuous (fun z : (V →L[ℝ] Y) × V => z.1 z.2) := by fun_prop
    apply ((H t ⟨le_rfl,ht.2⟩).1.const_mul C).mono' (hc.comp_stronglyMeasurable (hm.prodMk (Lp.stronglyMeasurable (F t)))).aestronglyMeasurable
    apply Eventually.of_forall
    intro ξ
    exact ((M ξ).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (bound ξ) (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
  let W := fun t => if ht : t ∈ Ioc 0 h then (Hv t ht).toL1 (v t) else 0
  have he (t : ℝ) (ht : t ∈ Ioc 0 h) : ⇑(W t) =ᵐ[μ] v t := by
    simp only [W,dif_pos ht]
    exact (Hv t ht).coeFn_toL1
  refine ⟨W,?_,he⟩
  have hcompact (a : ℝ) (ha : 0 < a) (hah : a ≤ h) : ContinuousOn W (Icc a h) := by
    obtain ⟨B,hB,H⟩ := fourierman_mild_wiener_moments μ wave hw hsub hν hh f A U hfree hfix (n*2) ha hah
    have inc : Icc a h ⊆ Ioc 0 h := fun _ ht => ⟨ha.trans_le ht.1,ht.2⟩
    apply fourierman_multiplier_continuousOn μ (Icc a h) (fun ξ => C*w ξ) M bound F W
      ((fourierman_unweight_continuousOn U).mono inc) (fun t ht => he t (inc ht)) (C^2 * B) (mul_nonneg (sq_nonneg _) hB)
    · intro t ht
      simpa only [w,fouriermanWienerWeight,mul_pow,pow_mul,mul_assoc] using (H t ht).1.const_mul (C^2)
    · intro t ht
      simp only [w,fouriermanWienerWeight,mul_pow,mul_assoc,integral_const_mul]
      simpa only [fouriermanWienerWeight,pow_mul] using mul_le_mul_of_nonneg_left (H t ht).2 (sq_nonneg C)
  intro t ht
  have h₁ : 0 < t/2 := by linarith [ht.1]
  have h₂ : t/2 < t := by linarith [ht.1]
  have hc := hcompact (t/2) h₁ (h₂.le.trans ht.2) t ⟨h₂.le,ht.2⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,(show Ioi (t/2) ∈ 𝓝[Ioc 0 h] t from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h₂))] with s hs hst
  exact ⟨hst.le,hs.2⟩

end MildMultipliers
section HeatGenerator
variable {d : ℕ} {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)
local notation "V" => EuclideanSpace ℂ (Fin d)

/-- Strong right derivative at the identity of the Fourier heat semigroup,
in the Wiener norm, for data with an integrable second wave moment. -/
theorem fourierman_heat_generator_limit {ν : ℝ} (hν : 0 < ν) (F Z : Lp V 1 μ)
    (hi : Integrable (fun ξ => (ν*‖wave ξ‖^2) * ‖F ξ‖) μ)
    (hZ : ⇑Z =ᵐ[μ] fun ξ => (-(ν*‖wave ξ‖^2)) • F ξ) :
    Tendsto (fun r : ℝ => r⁻¹ • (fouriermanHeatPropagator μ wave hw (max (ν*r) 0)
      (le_max_right _ _) F - F)) (𝓝[>] 0) (𝓝 Z) := by
  let c := fun ξ => ν*‖wave ξ‖^2
  let q := fun (r : ℝ) ξ => r⁻¹ * (Real.exp (-(r*c ξ))-1)
  let e := fun r ξ => ‖q r ξ + c ξ‖ * ‖F ξ‖
  have hc (ξ : G) : 0 ≤ c ξ := mul_nonneg hν.le (sq_nonneg _)
  have he (ξ : G) : Tendsto (fun r => e r ξ) (𝓝[>] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun r : ℝ => Real.exp (-(r*c ξ))) (-c ξ) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).mul_const (c ξ)).neg.exp) using 1 <;> simp
    have hq : Tendsto (fun r => q r ξ) (𝓝[>] 0) (𝓝 (-c ξ)) := by
      simpa only [zero_add,zero_mul,neg_zero,Real.exp_zero,smul_eq_mul] using hd.tendsto_slope_zero_right
    simpa [e] using (hq.add_const (c ξ)).norm.mul_const ‖F ξ‖
  have hlim : Tendsto (fun r => ∫ ξ, e r ξ ∂μ) (𝓝[>] 0) (𝓝 (∫ _ : G, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ => c ξ * ‖F ξ‖)
    · apply Eventually.of_forall
      intro r
      apply Measurable.aestronglyMeasurable
      dsimp only [e,q,c]
      fun_prop (disch := exact (Lp.stronglyMeasurable _).measurable)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      apply Eventually.of_forall
      intro ξ
      have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr'.le (hc ξ)))
      have lo : -c ξ ≤ q r ξ := by
        dsimp only [q]
        rw [← div_eq_inv_mul,le_div_iff₀ hr']
        linarith [Real.add_one_le_exp (-(r*c ξ)),mul_comm r (c ξ)]
      have up : q r ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr'.le) (sub_nonpos.mpr hexp)
      change ‖‖q r ξ + c ξ‖ * ‖F ξ‖‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · exact hi
    · exact Eventually.of_forall he
  rw [integral_zero] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  let S := fouriermanHeatPropagator μ wave hw (max (ν*r) 0) (le_max_right _ _)
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (r⁻¹ • (S F-F)) Z,Lp.coeFn_smul r⁻¹ (S F-F),Lp.coeFn_sub (S F) F,
    fourierman_propagator_ae μ wave hw (max (ν*r) 0) (le_max_right _ _) F,hZ] with ξ h₁ h₂ h₃ h₄ hz
  change S F ξ = _ at h₄
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,Pi.sub_apply,h₄,hz,max_eq_left (mul_nonneg hν.le hr'.le)]
  rw [show -(ν*r)*‖wave ξ‖^2 = -(r*c ξ) by dsimp [c]; ring]
  change e r ξ = ‖r⁻¹ • (Real.exp (-(r*c ξ)) • F ξ - F ξ) - (-c ξ) • F ξ‖
  have hs : Real.exp (-(r*c ξ)) • F ξ - F ξ = (Real.exp (-(r*c ξ))-1) • F ξ := by rw [sub_smul,one_smul]
  rw [hs,smul_smul,← sub_smul,sub_neg_eq_add,norm_smul]

/-- Along the measured mild restart, the viscous term exists as a
continuous Wiener velocity and is the strong heat derivative at every
positive elapsed time. -/
theorem fourierman_mild_heat_generator [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    [SFinite μ] [μ.IsAddRightInvariant] (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U) :
    ∃ Z : ℝ → Lp V 1 μ, ContinuousOn Z (Ioc 0 h) ∧ ∀ t ∈ Ioc 0 h,
      (⇑(Z t) =ᵐ[μ] fun ξ => (-(ν*‖wave ξ‖^2)) • fouriermanUnweight U t ξ) ∧
      Tendsto (fun r : ℝ => r⁻¹ • (fouriermanHeatPropagator μ wave hw (max (ν*r) 0)
        (le_max_right _ _) (fouriermanUnweight U t) - fouriermanUnweight U t)) (𝓝[>] 0) (𝓝 (Z t)) := by
  let c := fun ξ => ν*‖wave ξ‖^2
  let M := fun ξ => (-c ξ) • ContinuousLinearMap.id ℝ V
  have hc : ∀ ξ, 0 ≤ c ξ := fun ξ => mul_nonneg hν.le (sq_nonneg _)
  have hm : StronglyMeasurable M := by
    apply Measurable.stronglyMeasurable
    dsimp only [M,c]
    fun_prop
  have bound (ξ : G) : ‖M ξ‖ ≤ ν * fouriermanWienerWeight wave 4 ξ := by
    dsimp only [M]
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (hc ξ)]
    refine (mul_le_of_le_one_right (hc ξ) ContinuousLinearMap.norm_id_le).trans ?_
    apply mul_le_mul_of_nonneg_left _ hν.le
    dsimp only [fouriermanWienerWeight]
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    apply pow_le_pow_left₀ (norm_nonneg _)
    nlinarith [Real.sq_sqrt (norm_nonneg (wave ξ)),Real.sqrt_nonneg ‖wave ξ‖]
  obtain ⟨Z,hZ,hev⟩ := fourierman_mild_multiplier_path μ wave hw hsub hν hh f A U hfree hfix 4 M hm bound
  refine ⟨Z,hZ,fun t ht => ⟨hev t ht,?_⟩⟩
  apply fourierman_heat_generator_limit μ wave hw hν _ _ _ (hev t ht)
  apply (L1.integrable_coeFn (Z t)).norm.congr
  filter_upwards [hev t ht] with ξ he
  rw [he]
  change ‖(-c ξ) • fouriermanUnweight U t ξ‖ = _
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (hc ξ)]

end HeatGenerator


end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_multiplier_continuousOn
#print axioms Mejor.Fourierman.fourierman_mild_multiplier_path

#print axioms Mejor.Fourierman.fourierman_heat_generator_limit
#print axioms Mejor.Fourierman.fourierman_mild_heat_generator
