import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Spine.Bridges.M10_1

/-! # M10.3 · FORCED_UNIT_COMPENSATION_IDENTITY

Scope. ρ=λ₊ is locally integrable on [s,T), σ=(−λ)₊. The weighted velocity identity uses the
exact M10.1 balance and absolutely continuous scalar energy.

Registered identity. qₛ(t)+∫ₛᵗqₛρ=1. For v=qₛ^{1/4}u,
(‖v‖²_H)′+ν‖v‖²_V+σ‖v‖²_H/2=2qₛ^{1/4}Re⟨f,v⟩.

Proof status in the dossier. Derived on the registered inputs. The scalar identity follows for
every nonnegative locally integrable rate. The weighted identity uses an absolutely continuous
physical energy satisfying M10.1.

Dossier: endpoints/subspines/M10.3.md
-/

namespace AttackOnStokes.Bridges.M10_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  nu : ℝ
  start : ℝ
  terminal : ℝ
  clock : ℝ → ℝ
  positiveRate : ℝ → ℝ
  negativeRate : ℝ → ℝ
  weightedEnergy : ℝ → ℝ
  weightedDt : ℝ → ℝ
  weightedDiss : ℝ → ℝ
  weightedPairing : ℝ → ℝ

variable (ctx : Context)

/-- Every restart carries an exact scalar unit balance. Inputs: caloric_primitive_hasDerivAt. -/
def step1 : Prop :=
  ∀ t ∈ Set.Ico ctx.start ctx.terminal, ctx.clock t + (∫ r in ctx.start..t, ctx.clock r *
    ctx.positiveRate r) = 1

/-- The quarter-power rescaling cancels the positive rate in the physical energy. Inputs: S1,
complex_normSq_hasDerivAt. -/
def step2 : Prop :=
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo ctx.start ctx.terminal), ctx.weightedDt t + ctx.nu *
    ctx.weightedDiss t + ctx.negativeRate t * ctx.weightedEnergy t / 2 = 2 * (ctx.clock t ^ (1 / 4 :
    ℝ)) * ctx.weightedPairing t

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx

end

end AttackOnStokes.Bridges.M10_3

namespace AttackOnStokes.Bridges.M10_3

open MeasureTheory Set Filter
open scoped ENNReal Interval

noncomputable def action (ρ : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ r in s..t, ρ r
noncomputable def clock (ρ : ℝ → ℝ) (s t : ℝ) : ℝ := Real.exp (- action ρ s t)

/-- Composition with exp preserves absolute continuity on each compact prefix. -/
private theorem exp_ac {a b : ℝ} {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  have maps (x : ℝ) (hx : x ∈ uIcc a b) : f x ∈ Icc (-C) C := by
    simpa [Real.norm_eq_abs, abs_le] using hC x hx
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn (n := 1) (s := Icc (-C) C)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hdist => ?_⟩
  have hh := h E hE hdist
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, K * dist (f (E.2 i).1) (f (E.2 i).2) := by
      exact Finset.sum_le_sum fun i hi => hK.dist_le_mul _ (maps _ (hE.1 i hi).1)
        _ (maps _ (hE.1 i hi).2)
    _ = K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := (Finset.mul_sum ..).symm
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hh.le (by positivity)
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem clock_unit_on_prefix (ρ : ℝ → ℝ) {s t : ℝ} (h : IntervalIntegrable ρ volume s t) :
    clock ρ s t + (∫ r in s..t, clock ρ s r * ρ r) = 1 := by
  have ac : AbsolutelyContinuousOnInterval (clock ρ s) s t :=
    exp_ac (h.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  have hint : (∫ x in s..t, deriv (clock ρ s) x) = -(∫ x in s..t, clock ρ s x * ρ x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h.ae_hasDerivAt_integral] with x hx hxt
    have d := (hx (uIoc_subset_uIcc hxt) s left_mem_uIcc).neg.exp
    exact d.deriv.trans (by simp [clock, action])
  have hs : clock ρ s s = 1 := by simp [clock, action]
  linarith only [ac.integral_deriv_eq_sub, hs, hint]

/-- Every compact prefix has finite action. A countable rational exhaustion
yields the a.e. derivative all the way up to a possibly divergent endpoint. -/
theorem action_deriv_on_tail {s T : ℝ} {ρ : ℝ → ℝ}
    (loc : ∀ t ∈ Ico s T, IntervalIntegrable ρ volume s t) :
    ∀ᵐ t ∂volume.restrict (Ioo s T), HasDerivAt (action ρ s) (ρ t) t := by
  have atRat (q : ℚ) : ∀ᵐ t : ℝ, (q : ℝ) ∈ Ico s T → t ∈ Icc s (q : ℝ) →
      HasDerivAt (action ρ s) (ρ t) t := by
    by_cases hq : (q : ℝ) ∈ Ico s T
    · filter_upwards [(loc q hq).ae_hasDerivAt_integral] with t ht _ h
      exact ht (uIcc_of_le hq.1 ▸ h) s left_mem_uIcc
    · simp [hq]
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr atRat] with t ht h
  obtain ⟨q, hq, hT⟩ := exists_rat_btwn h.2
  exact ht q ⟨h.1.le.trans hq.le, hT⟩ ⟨h.1.le, hq.le⟩

noncomputable def weightedContext (s T : ℝ) (c : M10_1.Context) : Context where
  nu := c.nu
  start := s
  terminal := T
  clock := clock c.positiveRate s
  positiveRate := c.positiveRate
  negativeRate t := max (-c.rate t) 0
  weightedEnergy t := Real.exp (-action c.positiveRate s t / 2) * c.energy t
  weightedDt := deriv (fun t => Real.exp (-action c.positiveRate s t / 2) * c.energy t)
  weightedDiss t := Real.exp (-action c.positiveRate s t / 2) * c.diss t
  weightedPairing t := (clock c.positiveRate s t) ^ (1 / 4 : ℝ) * c.pairing t

/-- The restarted unit balance and the weighted physical balance for
v=q^(1/4)u. Differentiation of the locally integrable rate only occurs a.e. -/
theorem quarterPowerCompensation (s T : ℝ) (c : M10_1.Context)
    (energy : M10_1.conclusion c) (slab : Ioo s T ⊆ c.slab)
    (split : ∀ t ∈ Ioo s T, c.positiveRate t = max (c.rate t) 0)
    (loc : ∀ t ∈ Ico s T, IntervalIntegrable c.positiveRate volume s t)
    (dY : ∀ᵐ t ∂volume.restrict (Ioo s T), HasDerivAt c.energy (c.energyDt t) t) :
    let w := weightedContext s T c
    w.clock s = 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo s T), HasDerivAt w.clock (-w.positiveRate t * w.clock t) t) ∧
      conclusion w := by
  have ha := action_deriv_on_tail loc
  refine ⟨by simp [weightedContext, clock, action], ?_, fun t ht => clock_unit_on_prefix _ (loc t ht), ?_⟩
  · filter_upwards [ha] with t ht
    change HasDerivAt (fun x => Real.exp (-action c.positiveRate s x)) _ t
    simpa [weightedContext, clock, mul_comm] using ht.neg.exp
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, ha, dY] with t ht dA dy
    have dh := ((dA.neg.div_const 2).exp.mul dy).deriv
    have eb := (energy t (slab ht)).1
    have posneg : c.rate t = c.positiveRate t - max (-c.rate t) 0 := by
      rw [split t ht]
      rcases le_total (c.rate t) 0 with h | h <;> simp [h]
    let a := action c.positiveRate s t
    have hq : clock c.positiveRate s t ^ (1 / 4 : ℝ) =
        Real.exp (-a / 4) := by rw [clock, ← Real.exp_mul]; congr 1; ring
    have hexp : Real.exp (-a / 4) * Real.exp (-a / 4) = Real.exp (-a / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    change deriv _ t + c.nu * (Real.exp (-a / 2) * c.diss t) +
      max (-c.rate t) 0 * (Real.exp (-a / 2) * c.energy t) / 2 =
        2 * (clock c.positiveRate s t ^ (1 / 4 : ℝ)) *
          ((clock c.positiveRate s t ^ (1 / 4 : ℝ)) * c.pairing t)
    change deriv (fun x => Real.exp (-action c.positiveRate s x / 2) * c.energy x) t = _ at dh
    rw [dh, hq]
    change (Real.exp (-a / 2) * (-c.positiveRate t / 2) * c.energy t +
      Real.exp (-a / 2) * c.energyDt t) + _ + _ = _
    have eb' : c.energyDt t + c.nu * c.diss t +
        (max (-c.rate t) 0 - c.positiveRate t) * c.energy t / 2 = 2 * c.pairing t := by
      rw [posneg] at eb
      linarith only [eb]
    calc
      _ = Real.exp (-a / 2) * (c.energyDt t + c.nu * c.diss t +
          (max (-c.rate t) 0 - c.positiveRate t) * c.energy t / 2) := by ring
      _ = _ := by rw [eb', ← hexp]; ring

/-- The weighted quantities are those of the rescaled physical velocity in
the original pivot, including its forcing duality. -/
theorem weightedPivotReadout {V F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : M10_1.EnergyPivot V F H) (ν s T : ℝ) (slab : Set ℝ)
    (u : ℝ → V) (force : ℝ → F) (t : ℝ) :
    let c := M10_1.energyContext p ν slab u force
    let w := weightedContext s T c
    let v := (w.clock t ^ (1 / 4 : ℝ)) • u t
    w.weightedEnergy t = ‖p.embed v‖ ^ 2 ∧ w.weightedDiss t = ‖v‖ ^ 2 ∧
      w.weightedPairing t = p.duality (force t) v := by
  let c := M10_1.energyContext p ν slab u force
  let a := action c.positiveRate s t
  let k := clock c.positiveRate s t ^ (1 / 4 : ℝ)
  have hk : 0 ≤ k := Real.rpow_nonneg (Real.exp_pos _).le _
  have hk2 : k ^ 2 = Real.exp (-a / 2) := by
    dsimp [k, clock, a]
    rw [← Real.exp_mul, sq, ← Real.exp_add]
    congr 1
    ring
  change Real.exp (-a / 2) * ‖p.embed (u t)‖ ^ 2 = ‖p.embed (k • u t)‖ ^ 2 ∧
    Real.exp (-a / 2) * ‖u t‖ ^ 2 = ‖k • u t‖ ^ 2 ∧
    k * p.duality (force t) (u t) = p.duality (force t) (k • u t)
  simp [map_smul, norm_smul, Real.norm_of_nonneg hk, mul_pow, hk2, smul_eq_mul]

end AttackOnStokes.Bridges.M10_3

#print axioms AttackOnStokes.Bridges.M10_3.weightedPivotReadout
#print axioms AttackOnStokes.Bridges.M10_3.quarterPowerCompensation
