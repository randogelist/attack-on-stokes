import Spine.Bridges.ClockTrace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Spine.Bridges.M10_3

/-! # M10.4 · FORCED_TERMINAL_TRACE_ONE

Scope. M10.3. H is separable, u is strongly measurable, e=u/‖u‖ on u≠0 and P_u=e⊗e* there, with
ρ=P_u=0 on {u=0}.

Registered identity. Tr Πₛ([s,t])=1−exp(−∫ₛᵗρ), and Tr Πₛ([s,T))=1 ⇔ ∫ₛᵀρ=∞.

Proof status in the dossier. Derived on the registered inputs. Parseval and a coordinate
projection give local input. The variable projection, trace-class integral and terminal passage
are paper steps. Linking a singular trajectory to infinite action uses M10.2.

Dossier: endpoints/subspines/M10.4.md
-/

namespace AttackOnStokes.Bridges.M10_4

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  projector : ℝ → H
  rate : ℝ → ℝ
  positive : H → Prop
  trace : H →L[ℝ] ℝ
  start : ℝ
  terminal : ℝ

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (ctx : Context H)

def Context.action (t : ℝ) : ℝ := ∫ r in ctx.start..t, ctx.rate r

def Context.terminalAction : ℝ≥0∞ :=
  ∫⁻ r in Set.Ico ctx.start ctx.terminal, ENNReal.ofReal (ctx.rate r)

def Context.density (t : ℝ) : H := (Real.exp (-ctx.action t) * ctx.rate t) • ctx.projector t

/-- The restarted measure is supported on the specified half-open interval. -/
def Context.operatorMass (B : Set ℝ) : H :=
  ∫ t in B ∩ Set.Ico ctx.start ctx.terminal, ctx.density t

/-- The rank-one density is strongly measurable and has integrable trace norm. Inputs:
torusSobolevRankOne_repr. -/
def step1 : Prop :=
  (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ico ctx.start ctx.terminal),
    0 ≤ ctx.rate t ∧ ctx.positive (ctx.projector t) ∧
      (ctx.rate t ≠ 0 → ctx.trace (ctx.projector t) = 1)) ∧
  MeasureTheory.StronglyMeasurable (fun t : Set.Ico ctx.start ctx.terminal => ctx.density t.val) ∧
  MeasureTheory.IntegrableOn ctx.density (Set.Ico ctx.start ctx.terminal)

/-- Its integral is a positive, countably additive measure in trace norm. Inputs: S1, basis_energy. -/
def step2 : Prop :=
  (∀ B : Set ℝ, MeasurableSet B → ctx.positive (ctx.operatorMass B)) ∧ ∀ B : ℕ → Set ℝ, (∀ n,
    MeasurableSet (B n)) → Pairwise (fun i j => Disjoint (B i) (B j)) → HasSum (fun n =>
    ctx.operatorMass (B n)) (ctx.operatorMass (⋃ n, B n))

/-- Terminal trace reaches one precisely at infinite intrinsic action. Inputs: S2. -/
def step3 : Prop :=
  (∀ t ∈ Set.Ico ctx.start ctx.terminal, ctx.trace (ctx.operatorMass (Set.Icc ctx.start t)) = 1 -
    Real.exp (-ctx.action t)) ∧ (ctx.trace (ctx.operatorMass (Set.Ico ctx.start ctx.terminal)) = 1 ↔
    ctx.terminalAction = ⊤)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M10_4

namespace AttackOnStokes.Bridges.M10_4

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace

/-- Uniform nonnegative prefix integrals on the half-open lifetime imply
terminal integrability and preserve their uniform upper bound. -/
private theorem bounded_prefix_integral {s T C : ℝ} (hsT : s < T) {g : ℝ → ℝ}
    (hn : ∀ t, 0 ≤ g t) (loc : ∀ t ∈ Ico s T, IntervalIntegrable g volume s t)
    (bound : ∀ t ∈ Ico s T, (∫ x in s..t, g x) ≤ C) :
    IntegrableOn g (Ico s T) ∧ (∫ x in Ico s T, g x) ≤ C := by
  let b := fun x : Ioo s T => x.val
  let l := comap b (𝓝[<] T)
  have tend : Tendsto b l (𝓝 T) := (Filter.tendsto_comap (f := b) (x := 𝓝[<] T)).mono_right nhdsWithin_le_nhds
  have : l.NeBot := by
    change (comap b (𝓝[<] T)).NeBot
    rw [Filter.comap_neBot_iff_frequently]
    have hmem : Ioo s T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hsT
    exact (Filter.Eventually.mono hmem fun x hx => ⟨⟨x, hx⟩, rfl⟩).frequently
  have mem (x : Ioo s T) : b x ∈ Ico s T := ⟨x.property.1.le, x.property.2⟩
  have hi : IntegrableOn g (Ioc s T) := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := C) (l := l)
      (fun x => (loc (b x) (mem x)).1) tend
    filter_upwards with x
    simpa [intervalIntegral.integral_of_le (mem x).1, Real.norm_of_nonneg (hn _)] using bound (b x) (mem x)
  have hi' : IntegrableOn g (Ico s T) := by rwa [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
  have cov : AECover (volume.restrict (Ico s T)) l (fun x => Ioc s (b x)) :=
    aecover_Ico_of_Ioc (a := fun _ => s) tendsto_const_nhds tend
  refine ⟨hi', le_of_tendsto (cov.integral_tendsto_of_countably_generated hi') ?_⟩
  filter_upwards with x
  have sub : Ioc s (b x) ⊆ Ico s T := fun _ ht => ⟨ht.1.le,ht.2.trans_lt (mem x).2⟩
  rw [Measure.restrict_restrict_of_subset sub, ← intervalIntegral.integral_of_le (mem x).1]
  exact bound _ (mem x)

noncomputable def clockDensity (ρ : ℝ → ℝ) (s t : ℝ) := M10_3.clock ρ s t * ρ t

/-- The restarted positive density has total mass at most one; it equals
one precisely when the nonnegative action on the half-open lifetime is infinite. -/
theorem terminalClockMass {s T : ℝ} (hsT : s < T) (ρ : ℝ → ℝ) (hn : ∀ x, 0 ≤ ρ x)
    (loc : ∀ t ∈ Ico s T, IntervalIntegrable ρ volume s t)
    (meas : AEStronglyMeasurable ρ (volume.restrict (Ico s T))) :
    let w := clockDensity ρ s
    IntegrableOn w (Ico s T) ∧ (∫ t in Ico s T, w t) ≤ 1 ∧
      ((∫ t in Ico s T, w t) = 1 ↔ (∫⁻ t in Ico s T, ENNReal.ofReal (ρ t)) = ⊤) := by
  let w := clockDensity ρ s
  have nonneg (t : ℝ) : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (hn _)
  have locw (t : ℝ) (ht : t ∈ Ico s T) : IntervalIntegrable w volume s t := by
    apply (loc t ht).continuousOn_mul
    exact Real.continuous_exp.comp_continuousOn
      ((loc t ht).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg.continuousOn
  have balance (t : ℝ) (ht : t ∈ Ico s T) : M10_3.clock ρ s t + (∫ x in s..t, w x) = 1 :=
    M10_3.clock_unit_on_prefix _ (loc t ht)
  obtain ⟨hw,hm⟩ := bounded_prefix_integral hsT nonneg locw
    (C := 1) (fun t ht => by linarith only [balance t ht,(show 0 ≤ M10_3.clock ρ s t from (Real.exp_pos _).le)])
  let m := ∫ x in Ico s T, w x
  have prune (t : ℝ) (ht : t ∈ Ico s T) : (∫ x in s..t, w x) ≤ m := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set hw (ae_of_all _ nonneg)
      ((show Ioc s t ⊆ Ico s T from fun _ hx => ⟨hx.1.le,hx.2.trans_lt ht.2⟩).eventuallyLE)
  refine ⟨hw,hm, ?_⟩
  constructor
  · intro hm1
    by_contra hf
    have hr : IntegrableOn ρ (Ico s T) := ⟨meas, by
      simpa only [HasFiniteIntegral, Real.enorm_of_nonneg (hn _)] using (lt_top_iff_ne_top.mpr hf)⟩
    let A := ∫ x in Ico s T, ρ x
    have low (t : ℝ) (ht : t ∈ Ico s T) : Real.exp (-A) ≤ M10_3.clock ρ s t := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [M10_3.action, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_set hr (ae_of_all _ hn)
        ((show Ioc s t ⊆ Ico s T from fun _ hx => ⟨hx.1.le,hx.2.trans_lt ht.2⟩).eventuallyLE)
    have hsmall := (bounded_prefix_integral hsT nonneg locw (C := 1 - Real.exp (-A))
      (fun t ht => by linarith only [balance t ht,low t ht])).2
    linarith only [hm1,hsmall,Real.exp_pos (-A)]
  · intro htop
    by_contra hne
    have hpos : 0 < 1 - m := sub_pos.mpr (lt_of_le_of_ne hm hne)
    have upper (t : ℝ) (ht : t ∈ Ico s T) : (∫ x in s..t, ρ x) ≤ - Real.log (1-m) := by
      have h : 1-m ≤ M10_3.clock ρ s t := by linarith only [balance t ht,prune t ht]
      have hlog := Real.log_le_log hpos h
      rw [M10_3.clock,Real.log_exp] at hlog
      exact le_neg_of_le_neg hlog
    have hr := (bounded_prefix_integral hsT hn loc upper).1.hasFiniteIntegral
    simp only [HasFiniteIntegral, Real.enorm_of_nonneg (hn _), htop, lt_self_iff_false] at hr

private theorem action_measurable (s : ℝ) {ρ : ℝ → ℝ} (h : Measurable ρ) :
    Measurable (M10_3.action ρ s) := by
  let L : Set (ℝ × ℝ) := {p | s < p.2 ∧ p.2 ≤ p.1}
  let R : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ≤ s}
  have xl : MeasurableSet L := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  have xr : MeasurableSet R := (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have m (Z : Set (ℝ × ℝ)) (hz : MeasurableSet Z) :=
    (((h.comp measurable_snd).stronglyMeasurable.indicator hz).integral_prod_right' (ν := volume)).measurable
  have he (t : ℝ) : M10_3.action ρ s t =
      (∫ y : ℝ, L.indicator (fun p => ρ p.2) (t,y)) -
      (∫ y : ℝ, R.indicator (fun p => ρ p.2) (t,y)) := by
    change _ = (∫ y, (Ioc s t).indicator ρ y) - (∫ y, (Ioc t s).indicator ρ y)
    rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
    rfl
  rw [funext he]
  exact (m L xl).sub (m R xr)

section NativeTrace

open ClockTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} [Countable ι]

/-- Pair the actual bounded operator with its scalar trace. Positivity in
this representation certifies that the scalar is the full Hilbert-basis
diagonal sum. Trace-norm convergence of the operators is proved separately. -/
noncomputable def nativeContext (basis : HilbertBasis ι ℝ H) (u : ℝ → H)
    (ρ : ℝ → ℝ) (s T : ℝ) : Context ((H →L[ℝ] H) × ℝ) where
  projector t := (projector (u t), ‖direction (u t)‖ ^ 2)
  rate := ρ
  positive a := a.1.IsPositive ∧ HasSum (fun i => ⟪basis i, a.1 (basis i)⟫_ℝ) a.2
  trace := ContinuousLinearMap.snd ℝ _ _
  start := s
  terminal := T

omit [CompleteSpace H] [Countable ι] in
private theorem projectorTrace (b : HilbertBasis ι ℝ H) (x : H) :
    HasSum (fun i => ⟪b i, projector x (b i)⟫_ℝ) (‖direction x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner (direction x) (direction x)
  rw [real_inner_self_eq_norm_sq] at h
  convert! h using 1
  funext i
  simp only [projector, InnerProductSpace.rankOne_apply,real_inner_smul_right]

/-- Native terminal trace law and countable additivity. The registered
paired context and the bounded-operator measure agree on their first
coordinate; for positive remainders their Hilbert-basis trace norms tend to zero. -/
theorem nativeTerminalTrace (b : HilbertBasis ι ℝ H) (u : ℝ → H) (hu : StronglyMeasurable u)
    {s T : ℝ} (hsT : s < T) (ρ : ℝ → ℝ) (hn : ∀ t, 0 ≤ ρ t) (hm : Measurable ρ)
    (loc : ∀ t ∈ Ico s T, IntervalIntegrable ρ volume s t) (zero : ∀ t, u t = 0 → ρ t = 0) :
    let c := nativeContext b u ρ s T
    conclusion c ∧
      ∀ B : ℕ → Set ℝ, (∀ n, MeasurableSet (B n)) → Pairwise (fun i j => Disjoint (B i) (B j)) →
      Tendsto (fun J : Finset ℕ => positiveTraceNorm b
        ((c.operatorMass (⋃ n, B n)).1 - ∑ n ∈ J, (c.operatorMass (B n)).1)) atTop (nhds 0) := by
  let c := nativeContext b u ρ s T
  let w := clockDensity ρ s
  let μ := volume.restrict (Ico s T)
  obtain ⟨hw,_,hterm⟩ := terminalClockMass hsT ρ hn loc hm.aestronglyMeasurable
  have nw (t : ℝ) : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (hn _)
  have zw (t : ℝ) (ht : u t = 0) : w t = 0 := by simp [w,clockDensity,zero t ht]
  have wm : StronglyMeasurable w := ((action_measurable s hm).neg.exp.mul hm).stronglyMeasurable
  have paired : c.density = fun t => (ClockTrace.density u w t,w t) := by
    funext t
    apply Prod.ext
    · rfl
    · change w t * ‖direction (u t)‖ ^ 2 = w t
      rw [direction_norm]; split_ifs with h
      · simp [zw t h]
      · simp
  have dint : Integrable c.density μ := by
    rw [paired]
    exact (integrable_density hu hw).prodMk hw
  have mint (B : Set ℝ) (hB : MeasurableSet B) : c.operatorMass B =
      (ClockTrace.operatorMass u w μ B, ∫ t in B, w t ∂μ) := by
    have e : c.operatorMass B = ∫ t in B, c.density t ∂μ := by
      change _ = ∫ t in B, c.density t ∂volume.restrict (Ico s T)
      rw [Measure.restrict_restrict hB]
      rfl
    rw [e]
    have hi := dint.integrableOn (s := B)
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ (H →L[ℝ] H) ℝ) (∫ t in B, c.density t ∂μ) = _
      rw [← ContinuousLinearMap.integral_comp_comm _ hi,paired]; rfl
    · change (ContinuousLinearMap.snd ℝ (H →L[ℝ] H) ℝ) (∫ t in B, c.density t ∂μ) = _
      rw [← ContinuousLinearMap.integral_comp_comm _ hi,paired]; rfl
  refine ⟨⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩,?_⟩
  · filter_upwards with t
    refine ⟨hn t,⟨InnerProductSpace.isPositive_rankOne_self _,projectorTrace b _⟩,?_⟩
    intro ht
    change ‖direction (u t)‖ ^ 2 = 1
    rw [direction_norm,if_neg (fun h => ht (zero t h))]; norm_num
  · change StronglyMeasurable (fun t : Ico s T => c.density t.val)
    rw [paired]
    exact ((wm.smul (stronglyMeasurable_projector hu)).prodMk wm).comp_measurable measurable_subtype_coe
  · exact dint
  · intro B hmB
    change (c.operatorMass B).1.IsPositive ∧ _
    rw [mint B hmB]
    exact ⟨positive_mass hu hw nw B,mass_hasTrace b hu hw nw zw B⟩
  · intro B hmB hd
    have hh := hasSum_integral_iUnion hmB hd (dint.integrableOn (s := ⋃ i, B i))
    have mex (D : Set ℝ) (hd : MeasurableSet D) : c.operatorMass D = ∫ t in D, c.density t ∂μ := by
      change _ = ∫ t in D, c.density t ∂volume.restrict (Ico s T)
      rw [Measure.restrict_restrict hd]; rfl
    change HasSum (fun n => c.operatorMass (B n)) (c.operatorMass (⋃ n, B n))
    simp_rw [mex _ (hmB _),mex _ (MeasurableSet.iUnion hmB)]; exact hh
  · constructor
    · intro t ht
      change t ∈ Ico s T at ht
      change (c.operatorMass (Icc s t)).2 = 1 - M10_3.clock ρ s t
      rw [mint _ measurableSet_Icc]
      change (∫ x in Icc s t, w x ∂volume.restrict (Ico s T)) = _
      have sub : Icc s t ⊆ Ico s T := fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩
      rw [Measure.restrict_restrict_of_subset sub,integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht.1]
      have hu := M10_3.clock_unit_on_prefix ρ (loc t ht)
      change M10_3.clock ρ s t + (∫ x in s..t, w x) = 1 at hu
      linarith only [hu]
    · change (c.operatorMass (Ico s T)).2 = 1 ↔ _
      rw [mint _ measurableSet_Ico]
      change (∫ x in Ico s T,w x ∂volume.restrict (Ico s T)) = 1 ↔ _
      rw [Measure.restrict_restrict_of_subset (Subset.rfl : Ico s T ⊆ _)]
      exact hterm
  · intro B hmB hd
    change Tendsto (fun J : Finset ℕ => positiveTraceNorm b
      ((c.operatorMass (⋃ n, B n)).1 - ∑ n ∈ J, (c.operatorMass (B n)).1)) atTop (nhds 0)
    simp_rw [mint _ (MeasurableSet.iUnion hmB),mint _ (hmB _)]
    exact (traceNormAdditivity b hu hw nw zw B hmB hd).2.2

end NativeTrace

end AttackOnStokes.Bridges.M10_4

#print axioms AttackOnStokes.Bridges.M10_4.nativeTerminalTrace
#print axioms AttackOnStokes.Bridges.M10_4.terminalClockMass
