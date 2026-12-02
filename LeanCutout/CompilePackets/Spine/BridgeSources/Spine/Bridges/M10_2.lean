import Spine.Bridges.ClockCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space
import Spine.Bridges.M10_1
import Spine.Bridges.M4_3

/-! # M10.2 · FORCED_INTRINSIC_ACTION_CONTINUATION

Scope. M10.1 holds up to finite T. ∫ₛᵀρ<∞ and f∈L²(s,T;V′). For continuation assume a native
forced local theory at the same regularity with forcing extending beyond T and compatible
low-frequency control.

Registered identity. ∫ₛᵀρ<∞ and f∈L²V′ imply supₛ≤ₜ<T Y(t)+∫ₛᵀZ<∞. With a matching forced
restart, a finite singular endpoint implies ∫ₛᵀρ=∞.

Proof status in the dossier. Derived on the registered inputs. Same-class forced local
existence, uniqueness, trace compatibility and the continuation of the force are the remaining
physical hypotheses.

Dossier: endpoints/subspines/M10.2.md
-/

namespace AttackOnStokes.Bridges.M10_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  start : ℝ
  terminal : ℝ
  action : ℝ≥0∞
  forceSq : ℝ≥0∞
  diss : ℝ≥0∞
  energy : ℝ → ℝ≥0∞
  finiteGraph : X → Prop
  solution : X
  traceAt : X → ℝ → A
  matchedForcedRestart : Prop
  singular : Prop

variable {A X : Type*} [TopologicalSpace A] (ctx : Context A X)

/-- Finite action controls both the energy supremum and total dissipation up to T. Inputs:
linear_dissipation_integrating_factor_antitone. -/
def step1 : Prop :=
  ctx.action < ⊤ → ctx.forceSq < ⊤ → (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Set.Ico ctx.start ctx.terminal,
    ctx.energy t ≤ M) ∧ ctx.diss < ⊤

/-- The same physical trajectory has finite critical graph norm and an endpoint trace. Inputs: S1,
criticalEnergy_interpolation, CRITICAL_HHALF_STRONG_TRACE_OF_INTEGRAL_EVOLUTION. -/
def step2 : Prop :=
  ctx.action < ⊤ → ctx.forceSq < ⊤ → ctx.finiteGraph ctx.solution ∧ ∃ a : A, Filter.Tendsto
    (ctx.traceAt ctx.solution) (nhdsWithin ctx.terminal (Set.Iio ctx.terminal)) (nhds a)

/-- A compatible forced restart contradicts a genuine finite singular endpoint. Inputs: S2,
maximal_classical_lifetime_eq_top_of_uniform_H1. -/
def step3 : Prop :=
  ctx.matchedForcedRestart → ctx.forceSq < ⊤ → ctx.singular → ctx.action = ⊤

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M10_2

namespace AttackOnStokes.Bridges.M10_2

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology

/-- Finite action bounds energy and total dissipation up to the open
endpoint. The norm integral bound is uniform in the right endpoint. -/
theorem finiteActionBounds {s T κ : ℝ} (hsT : s < T) (hk : 0 < κ)
    (β y z g : ℝ → ℝ) (hb : ∀ t, 0 ≤ β t) (hy0 : ∀ t, 0 ≤ y t)
    (hz0 : ∀ t, 0 ≤ z t) (hg0 : ∀ t, 0 ≤ g t)
    (hβ : IntervalIntegrable β volume s T) (hg : IntervalIntegrable g volume s T)
    (hy : ∀ b ∈ Ico s T, AbsolutelyContinuousOnInterval y s b)
    (hz : ∀ b ∈ Ico s T, IntervalIntegrable z volume s b)
    (hpaid : ∀ᵐ r ∂volume.restrict (Ioo s T),
      deriv y r + κ * z r ≤ β r * y r + g r) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t ∈ Ico s T, y t ≤ B) ∧ IntegrableOn z (Ioc s T) := by
  let L := Real.exp (∫ x in s..T, β x)
  let B := L * (y s + ∫ x in s..T, g x)
  have hL : 0 < L := Real.exp_pos _
  have bg : 0 ≤ ∫ x in s..T, g x := intervalIntegral.integral_nonneg_of_forall hsT.le hg0
  have Bpos : 0 ≤ B := mul_nonneg hL.le (add_nonneg (hy0 s) bg)
  have hfull (b : ℝ) (h : b ∈ Ico s T) :
      y b + κ * (∫ x in s..b, z x) ≤ B := by
    have sub : uIcc s b ⊆ uIcc s T := by
      rw [uIcc_of_le h.1, uIcc_of_le hsT.le]; exact Icc_subset_Icc le_rfl h.2.le
    let E := fun r => Real.exp (ClockCalculus.tail β b r)
    have he := (ClockCalculus.exp_ac (ClockCalculus.tail_ac (hβ.mono_set sub))).continuousOn
    have hi := (ClockCalculus.integrated_budget h.1 β y z g (hy b h)
      (hβ.mono_set sub) (hz b h) (hg.mono_set sub)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl h.2.le) hpaid)).2 b ⟨h.1, le_rfl⟩
    have er (r : ℝ) (hr : r ∈ Icc s b) : 1 ≤ E r ∧ E r ≤ L := by
      dsimp [E, L]
      rw [ClockCalculus.tail_eq]
      exact ⟨Real.one_le_exp (intervalIntegral.integral_nonneg_of_forall hr.2 hb),
        Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval hr.1 hr.2 h.2.le
          (ae_of_all _ hb) hβ)⟩
    have lower := intervalIntegral.integral_mono_on h.1 (hz b h) ((hz b h).continuousOn_mul he)
      (fun r hr => by simpa only [one_mul] using mul_le_mul_of_nonneg_right (er r hr).1 (hz0 r))
    have upper := intervalIntegral.integral_mono_on h.1 ((hg.mono_set sub).continuousOn_mul he)
      ((hg.mono_set sub).const_mul L)
      (fun r hr => mul_le_mul_of_nonneg_right (er r hr).2 (hg0 r))
    rw [intervalIntegral.integral_const_mul] at upper
    have gg := intervalIntegral.integral_mono_interval le_rfl h.1 h.2.le (ae_of_all _ hg0) hg
    have hi' : y b + κ * (∫ x in s..b, E x * z x) ≤ E s * y s + ∫ x in s..b, E x * g x := by
      simpa only [ClockCalculus.budget, ClockCalculus.tail_eq, intervalIntegral.integral_same,
        Real.exp_zero, one_mul, add_zero, E] using hi
    have hup := (mul_le_mul_of_nonneg_right (er s ⟨le_rfl, h.1⟩).2 (hy0 s))
    dsimp only [B]
    linarith only [mul_le_mul_of_nonneg_left lower hk.le, hi', hup, upper,
      mul_le_mul_of_nonneg_left gg hL.le]
  have zpos (t : ℝ) (ht : t ∈ Ico s T) : 0 ≤ ∫ x in s..t, z x :=
    intervalIntegral.integral_nonneg_of_forall ht.1 hz0
  refine ⟨B, Bpos, fun t ht => by linarith only [hfull t ht, mul_nonneg hk.le (zpos t ht)], ?_⟩
  let b := fun x : Ioo s T => x.val
  have tend : Tendsto b (comap b (𝓝[<] T)) (𝓝 T) :=
    (Filter.tendsto_comap (f := b) (x := 𝓝[<] T)).mono_right nhdsWithin_le_nhds
  have existsx : (comap b (𝓝[<] T)).NeBot := by
    rw [Filter.comap_neBot_iff_frequently]
    have hmem : Ioo s T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hsT
    exact (Filter.Eventually.mono hmem fun x hx => ⟨⟨x, hx⟩, rfl⟩).frequently
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
    (I := B / κ) (l := comap b (𝓝[<] T)) (fun x => (hz (b x) ⟨x.property.1.le, x.property.2⟩).1) tend
  filter_upwards with x
  have hx : b x ∈ Ico s T := ⟨x.property.1.le, x.property.2⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (hz0 _)]
  rw [← intervalIntegral.integral_of_le hx.1, le_div_iff₀ hk]
  linarith only [hfull (b x) hx, hy0 (b x)]

section Physical

variable {V F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : M10_1.EnergyPivot V F H)

/-- The residual is the time derivative on a projected forced trajectory. -/
def residual (ν : ℝ) (force : ℝ → F) (u : ℝ → V) (t : ℝ) : F :=
  force t - ν • p.stokes (u t) - p.convection (u t) (u t)

/-- These conditions retain the V dissipation and interpolated critical L⁴
budget, and square integrability of Stokes, convection and the residual in V'. -/
def finiteNativeGraph (ν s T : ℝ) (force : ℝ → F) (crit : V → ℝ) (u : ℝ → V) : Prop :=
  let μ := volume.restrict (Ioc s T)
  Integrable (fun t => ‖u t‖ ^ 2) μ ∧ Integrable (fun t => crit (u t) ^ 4) μ ∧
  MemLp (fun t => p.stokes (u t)) 2 μ ∧ MemLp (fun t => p.convection (u t) (u t)) 2 μ ∧
  MemLp (residual p ν force u) 2 μ

private theorem finiteNonneg {f : ℝ → ℝ} {μ : Measure ℝ} (hm : AEStronglyMeasurable f μ)
    (hn : ∀ t, 0 ≤ f t) (h : (∫⁻ t, ENNReal.ofReal (f t) ∂μ) < ∞) : Integrable f μ :=
  ⟨hm, by simpa only [HasFiniteIntegral, Real.enorm_of_nonneg (hn _)] using h⟩

/-- All predicates in the continuation test use the very same forcing, times,
and pivot trajectory. The native solution class determines the horizon trace
and any required low-frequency condition on restart data. -/
noncomputable def continuationContext (ν s T : ℝ) (u : ℝ → V) (force : ℝ → F) (crit : V → ℝ)
    (solutionOn : (ℝ → F) → ℝ → ℝ → (ℝ → H) → Prop) (low : H → Prop) : Context H (ℝ → V) where
  start := s
  terminal := T
  action := ∫⁻ t in Ioc s T, ENNReal.ofReal (max (M10_1.directionalRate p ν (u t)) 0)
  forceSq := ∫⁻ t in Ioc s T, ENNReal.ofReal (‖force t‖ ^ 2)
  diss := ∫⁻ t in Ioc s T, ENNReal.ofReal (‖u t‖ ^ 2)
  energy t := ENNReal.ofReal (‖p.embed (u t)‖ ^ 2)
  finiteGraph := finiteNativeGraph p ν s T force crit
  solution := u
  traceAt v t := p.embed (v t)
  matchedForcedRestart := ∀ a, low a → ∃ b > T, ∃ v, solutionOn force T b v ∧ v T = a
  singular := ¬ ∃ b > T, ∃ v, solutionOn force s b v ∧ EqOn v (fun t => p.embed (u t)) (Ico s T)

theorem forcedContinuation {ν s T : ℝ} (hν : 0 < ν) (hsT : s < T)
    (u : ℝ → V) (force : ℝ → F) (crit : V → ℝ)
    (solutionOn : (ℝ → F) → ℝ → ℝ → (ℝ → H) → Prop) (low : H → Prop)
    (front : solutionOn force s T (fun t => p.embed (u t)))
    (energy : M10_1.conclusion (M10_1.energyContext p ν (Ioo s T) u force))
    (measRate : AEStronglyMeasurable (fun t => max (M10_1.directionalRate p ν (u t)) 0)
      (volume.restrict (Ioc s T)))
    (measForce : AEStronglyMeasurable force (volume.restrict (Ioc s T)))
    (measCrit : AEStronglyMeasurable (fun t => crit (u t) ^ 4) (volume.restrict (Ioc s T)))
    (measStokes : AEStronglyMeasurable (fun t => p.stokes (u t)) (volume.restrict (Ioc s T)))
    (measBilinear : AEStronglyMeasurable (fun t => p.convection (u t) (u t)) (volume.restrict (Ioc s T)))
    (ac : ∀ b ∈ Ico s T, AbsolutelyContinuousOnInterval (fun t => ‖p.embed (u t)‖ ^ 2) s b)
    (localDiss : ∀ b ∈ Ico s T, IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume s b)
    (interp : ∀ x, crit x ^ 4 ≤ ‖p.embed x‖ ^ 2 * ‖x‖ ^ 2)
    (K₁ K₂ : ℝ) (stokes : ∀ x, ‖p.stokes x‖ ^ 2 ≤ K₁ * ‖x‖ ^ 2)
    (bilinear : ∀ x, ‖p.convection x x‖ ^ 2 ≤ K₂ * crit x ^ 4)
    (trace : ∀ w, solutionOn force s T (fun t => p.embed (w t)) →
      finiteNativeGraph p ν s T force crit w → ∃ a : H,
        Tendsto (fun t => p.embed (w t)) (𝓝[<] T) (𝓝 a) ∧ low a)
    (glue : ∀ w b v a, T < b → solutionOn force s T w → Tendsto w (𝓝[<] T) (𝓝 a) →
      solutionOn force T b v → v T = a →
      ∃ U, solutionOn force s b U ∧ EqOn U w (Ico s T) ∧ EqOn U v (Icc T b)) :
    conclusion (continuationContext p ν s T u force crit solutionOn low) := by
  let c := continuationContext p ν s T u force crit solutionOn low
  let μ := volume.restrict (Ioc s T)
  let ρ := fun t => max (M10_1.directionalRate p ν (u t)) 0
  let y := fun t => ‖p.embed (u t)‖ ^ 2
  let z := fun t => ‖u t‖ ^ 2
  have full (ha : c.action < ⊤) (hf : c.forceSq < ⊤) :
      ∃ B, 0 ≤ B ∧ (∀ t ∈ Ico s T, y t ≤ B) ∧ finiteNativeGraph p ν s T force crit u := by
    have hr : Integrable ρ μ := finiteNonneg measRate (fun _ => le_max_right _ _) ha
    have hf' : Integrable (fun t => ‖force t‖ ^ 2) μ :=
      finiteNonneg (measForce.norm.pow 2) (fun _ => sq_nonneg _) hf
    have hβ : IntervalIntegrable (fun t => (1/2 : ℝ) * ρ t) volume s T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsT.le]
      exact hr.const_mul _
    have hg : IntervalIntegrable (fun t => (2 / ν) * ‖force t‖ ^ 2) volume s T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsT.le]
      exact hf'.const_mul _
    have paid : ∀ᵐ r ∂volume.restrict (Ioo s T),
        deriv y r + (ν/2) * z r ≤ ((1/2:ℝ) * ρ r) * y r + (2/ν) * ‖force r‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr'
      have h := (energy r hr').2
      change deriv y r + ν * z r / 2 ≤ ρ r * y r / 2 + 2 * ‖force r‖ ^ 2 / ν at h
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    obtain ⟨B,hB,hE,hz⟩ := finiteActionBounds hsT (half_pos hν) _ y z _
      (fun r => mul_nonneg (by norm_num) (le_max_right _ _)) (fun _ => sq_nonneg _)
      (fun _ => sq_nonneg _) (fun r => mul_nonneg (by positivity) (sq_nonneg _))
      hβ hg ac localDiss paid
    have zero : Integrable (fun _ : ℝ => (0 : ℝ)) μ := integrable_zero _ _ _
    have h4 : Integrable (fun t => crit (u t) ^ 4) μ := by
      apply integrable_of_le_of_le measCrit (ae_of_all _ fun _ => by positivity) _ zero (hz.const_mul B)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne T)] with t ht ht'
      exact (interp _).trans (mul_le_mul_of_nonneg_right
        (hE t ⟨ht.1.le, lt_of_le_of_ne ht.2 ht'⟩) (sq_nonneg _))
    have hS : MemLp (fun t => p.stokes (u t)) 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm measStokes).mpr
      exact integrable_of_le_of_le (measStokes.norm.pow 2)
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun t => stokes (u t)) zero (hz.const_mul K₁)
    have hN : MemLp (fun t => p.convection (u t) (u t)) 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm measBilinear).mpr
      exact integrable_of_le_of_le (measBilinear.norm.pow 2)
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun t => bilinear (u t)) zero (h4.const_mul K₂)
    have hF := (memLp_two_iff_integrable_sq_norm measForce).mpr hf'
    exact ⟨B,hB,hE,hz,h4,hS,hN,(hF.sub (hS.const_smul ν)).sub hN⟩
  have tr (ha : c.action < ⊤) (hf : c.forceSq < ⊤) :
      c.finiteGraph c.solution ∧ ∃ a, Tendsto (c.traceAt c.solution) (𝓝[<] T) (𝓝 a) ∧ low a := by
    obtain ⟨_,_,_,hg⟩ := full ha hf
    exact ⟨hg,trace u front hg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ha hf
    obtain ⟨B,_,hB,hg⟩ := full ha hf
    refine ⟨⟨ENNReal.ofReal B, ENNReal.ofReal_lt_top, fun t ht => ENNReal.ofReal_le_ofReal (hB t ht)⟩, ?_⟩
    change (∫⁻ t in Ioc s T, ENNReal.ofReal (‖u t‖ ^ 2)) < ⊤
    simpa only [HasFiniteIntegral, Real.enorm_of_nonneg (sq_nonneg _)] using hg.1.hasFiniteIntegral
  · intro ha hf
    obtain ⟨hg,a,htr,_⟩ := tr ha hf
    exact ⟨hg,a,htr⟩
  · intro restart hf singular
    by_contra hn
    obtain ⟨_,a,htr,hlow⟩ := tr (lt_top_iff_ne_top.mpr hn) hf
    obtain ⟨b,hb,v,hv,hv0⟩ := restart a hlow
    obtain ⟨U,hu,hagree,_⟩ := glue _ b v a hb front htr hv hv0
    exact singular ⟨b,hb,U,hu,hagree⟩

end Physical

end AttackOnStokes.Bridges.M10_2

#print axioms AttackOnStokes.Bridges.M10_2.forcedContinuation
