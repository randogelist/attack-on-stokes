import Spine.Bridges.CriticalMomentumTimeSmooth
import Spine.Bridges.CriticalCanonicalEvolution

namespace AttackOnStokes.Bridges.CriticalCanonicalTimeSmooth

open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalMetric CriticalLifetime CriticalEndpoint
open CriticalVelocityContinuity CriticalVelocityIntegrability Mejor.Fourierman
open scoped ENNReal Interval Topology ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {G : Type*} [MeasurableSpace G]

/-- A common physical-frequency convention for arbitrary time sets, including the initial endpoint. -/
def SmoothOnMoments (μ : Measure G) (freq : G → EuclideanSpace ℝ (Fin d)) (O : Set ℝ)
    (f : ℝ → G → Velocity d) : Prop :=
  ∀ j : ℕ, ∃ U : ℝ → Lp (Velocity d) 1 μ, ContDiffOn ℝ ∞ U O ∧
    ∀ t ∈ O, ⇑(U t) =ᵐ[μ] fun ξ => (1+‖freq ξ‖)^j • f t ξ

/-- Smooth time evolution of each Fourier velocity curve on the open slab. -/
abbrev SmoothMoments (μ : Measure G) (freq : G → EuclideanSpace ℝ (Fin d)) (a b : ℝ)
    (f : ℝ → G → Velocity d) := SmoothOnMoments μ freq (Ioo a b) f

variable (μ : Measure G)
local notation "E" => Lp (Velocity d) 1 μ

/-- Apply (αr+β)^j to a family whose kth element represents r^k. -/
private def affine (α β : ℝ) (U : ℕ → ℝ → E) : ℕ → ℕ → ℝ → E
  | 0,k,t => U k t
  | n+1,k,t => α • affine α β U n (k+1) t + β • affine α β U n k t

private theorem affine_rep {O : Set ℝ} (v : G → ℝ) (α β : ℝ) (F : ℝ → E) (U : ℕ → ℝ → E)
    (u : ∀ k t, t ∈ O → ⇑(U k t) =ᵐ[μ] fun ξ => (v ξ)^k • F t ξ) :
    ∀ n k t, t ∈ O → ⇑(affine μ α β U n k t) =ᵐ[μ] fun ξ =>
      ((α*v ξ+β)^n * (v ξ)^k) • F t ξ := by
  intro n
  induction n with
  | zero => intro k t ht; simpa [affine] using u k t ht
  | succ n ih =>
    intro k t ht
    let x := affine μ α β U n (k+1) t
    let y := affine μ α β U n k t
    filter_upwards [Lp.coeFn_add (α • x) (β • y),Lp.coeFn_smul α x,Lp.coeFn_smul β y,
      ih (k+1) t ht,ih k t ht] with ξ he hx hy hf hg
    change (α • x + β • y) ξ = _
    change x ξ = _ at hf
    change y ξ = _ at hg
    rw [he,Pi.add_apply,hx,hy,Pi.smul_apply,Pi.smul_apply,hf,hg,smul_smul,smul_smul,←add_smul]
    congr 1
    rw [pow_succ (α*v ξ+β),pow_succ (v ξ)]
    ring

private theorem affine_cont {O : Set ℝ} (α β : ℝ) (U : ℕ → ℝ → E)
    (h : ∀ k, ContinuousOn (U k) O) : ∀ n k, ContinuousOn (affine μ α β U n k) O := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact fun k => ((ih (k+1)).const_smul α).add ((ih k).const_smul β)

private theorem affine_smooth {O : Set ℝ} (α β : ℝ) (U : ℕ → ℝ → E)
    (h : ∀ k, ContDiffOn ℝ ∞ (U k) O) : ∀ n k, ContDiffOn ℝ ∞ (affine μ α β U n k) O := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro k
    change ContDiffOn ℝ ∞ (fun t => α • affine μ α β U n (k+1) t + β • affine μ α β U n k t) O
    exact (contDiffOn_const (c:=α) |>.smul (ih (k+1))).add
      (contDiffOn_const (c:=β) |>.smul (ih k))

/-- The measured physical wave uses a constant frequency scale. The positive-slab velocity
moment families and the single physical evolution identity yield smooth temporal moments
in the original unscaled frequency convention. -/
theorem of_evolution_closed [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    [SFinite μ] [μ.IsAddRightInvariant] (freq : G → EuclideanSpace ℝ (Fin d))
    (wave : G → Velocity d) (hw : Measurable wave) {c : ℝ} (hc : 0 < c)
    (hn : ∀ ξ, ‖wave ξ‖ = c * ‖freq ξ‖)
    (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖) (ν : ℝ)
    {a b : ℝ} (hab : a < b) (f : ℝ → G → Velocity d)
    (hf : ∀ j : ℕ, UniformL1 μ a b (fun t ξ => (1+‖freq ξ‖)^j • f t ξ))
    (F R : ℝ → E) (rep : ∀ t ∈ Icc a b, ⇑(F t) =ᵐ[μ] f t)
    (rate : ∀ t ∈ Icc a b, ⇑(R t) =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t))
    (dF : ∀ t ∈ Icc a b, HasDerivWithinAt F (R t) (Icc a b) t) :
    SmoothOnMoments μ freq (Icc a b) f := by
  classical
  choose v C cv hv using hf
  let V (j : ℕ) (t : ℝ) := if ht : t ∈ Icc a b then v j ⟨t,ht⟩ else 0
  have vat (j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) : V j t = v j ⟨t,ht⟩ := dif_pos ht
  have vC (j : ℕ) : ContinuousOn (V j) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (cv j).congr
    intro t
    exact (vat j t.property).symm
  have vr (j : ℕ) (t : ℝ) (h : t ∈ Icc a b) : ⇑(V j t) =ᵐ[μ] fun ξ =>
      (1+‖freq ξ‖)^j • F t ξ := by
    have hc := h
    filter_upwards [(hv j ⟨t,hc⟩).2,rep t hc] with ξ he hF
    rw [vat j hc,hF]; exact he
  let W (j : ℕ) := affine μ c (-c) V j 0
  have wr (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : ⇑(W j t) =ᵐ[μ] fun ξ =>
      ‖wave ξ‖^j • F t ξ := by
    apply (affine_rep μ (fun ξ => 1+‖freq ξ‖) c (-c) F V vr j 0 t ht).trans
    apply Filter.Eventually.of_forall
    intro ξ
    simp only [pow_zero,mul_one,hn]
    rw [show c*(1+‖freq ξ‖) + -c = c*‖freq ξ‖ by ring]
  have sm := CriticalMomentumTimeSmooth.onSlab μ wave hw hab hsub ν F W
    (fun j => affine_cont μ c (-c) V vC j 0) wr (fun t ht =>
      ⟨R t,dF t ht,
       rate t ht⟩)
  intro j
  refine ⟨affine μ c⁻¹ 1 W j 0,affine_smooth μ c⁻¹ 1 W sm j 0,?_⟩
  intro t ht
  filter_upwards [affine_rep μ (fun ξ => ‖wave ξ‖) c⁻¹ 1 F W wr j 0 t ht,
    rep t ht] with ξ he hF
  rw [he,hF,hn,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul,pow_zero,mul_one,add_comm]

theorem of_evolution [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    [SFinite μ] [μ.IsAddRightInvariant] (freq : G → EuclideanSpace ℝ (Fin d))
    (wave : G → Velocity d) (hw : Measurable wave) {c : ℝ} (hc : 0 < c)
    (hn : ∀ ξ, ‖wave ξ‖ = c * ‖freq ξ‖)
    (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖) (ν : ℝ)
    {a b : ℝ} (f : ℝ → G → Velocity d)
    (hf : ∀ j : ℕ, UniformL1 μ a b (fun t ξ => (1+‖freq ξ‖)^j • f t ξ))
    (F R : ℝ → E) (rep : ∀ t ∈ Icc a b, ⇑(F t) =ᵐ[μ] f t)
    (rate : ∀ t ∈ Icc a b, ⇑(R t) =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t))
    (dF : ∀ t ∈ Icc a b, HasDerivWithinAt F (R t) (Icc a b) t) :
    SmoothMoments μ freq a b f := by
  by_cases hab : a < b
  · intro j
    obtain ⟨U,cs,repU⟩ := of_evolution_closed μ freq wave hw hc hn hsub ν hab f hf F R rep rate dF j
    exact ⟨U,cs.mono Ioo_subset_Icc_self,fun t ht => repU t (Ioo_subset_Icc_self ht)⟩
  · intro j
    refine ⟨fun _ => 0,contDiffOn_const,?_⟩
    intro t ht
    exact (hab (ht.1.trans ht.2)).elim

/-- The actual critical small-data whole-space velocity is time-smooth in every
polynomial-weighted Fourier L¹ norm on each positive open time slab. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hlt : δ < T) :
    SmoothMoments volume id δ T (fun t => coefficients _ ((n:ℝ)/2)
      (velocity _ true (SpatialFlux.Euclidean.B n) hν a t)) := by
  obtain ⟨F,R,_,_,rep,rate,_,dF⟩ := CriticalCanonicalEvolution.euclidean n hν a small hd hlt
  exact of_evolution volume id _ (by unfold fouriermanWave; fun_prop)
    (c:=2*Real.pi) (by positivity) CriticalCanonicalRate.wave_norm
    (CriticalCanonicalRate.wave_sub id (fun _ _ => rfl)) ν _
    (CriticalVelocityFamilies.euclidean n hν a small hd hlt.le) F R rep rate dF

/-- The actual zero-mean periodic velocity on the full integer lattice satisfies the
same time-smoothness conclusion in all dimensions d≥2. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hlt : δ < T) :
    SmoothMoments Measure.count latticeFrequency δ T (fun t =>
      CriticalSpatialSynthesis.periodicCoefficients n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t)) := by
  obtain ⟨F,R,_,_,rep,rate,_,dF⟩ := CriticalCanonicalEvolution.periodic n hν a small hd hlt
  have sub (x y : Fin (n+2) → ℤ) : latticeFrequency (x-y) = latticeFrequency x - latticeFrequency y := by
    ext i; simp [latticeFrequency]
  exact of_evolution _ latticeFrequency _ (measurable_of_countable _) (c:=2*Real.pi)
    (by positivity) (fun k => CriticalCanonicalRate.wave_norm (latticeFrequency k))
    (CriticalCanonicalRate.wave_sub latticeFrequency sub) ν _
    (CriticalVelocityFamilies.periodic n hν a small hd hlt.le) F R rep rate dF

#print axioms euclidean
#print axioms periodic

end
end AttackOnStokes.Bridges.CriticalCanonicalTimeSmooth
