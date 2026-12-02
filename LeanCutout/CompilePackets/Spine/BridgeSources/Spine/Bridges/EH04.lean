import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Spine.Bridges.EH02
import Spine.Bridges.EH03

/-! # EH04 · GGH_EHRENFEST_INFINITE_FLUX_OBSTRUCTION

Scope. At an actual finite accessible endpoint, EH03 and bounded-layer closure give q=q_W→0.
Orient τ toward the endpoint. Use q locally absolutely continuous and positive, and the
prescribed tower weight φ with a positive charge c_j on each band [1/b_(j+1),1/b_j], ∑c_j=∞.

Registered identity. ∫ₐᵇ−⟨ψ,[W,K]ψ⟩/φ(q_W) dτ = Θ(q_W(b))−Θ(q_W(a)); the oriented improper
integral diverges at an accessible endpoint.

Proof status in the dossier. Derived on the registered inputs. The scalar log identity is
reusable. The piecewise Osgood observable and its a.e. chain rule are on log amplitude. A
physical-time reciprocal-threshold or stopped-drift theorem proves a different implication.

Dossier: endpoints/subspines/EH04.md
-/

namespace AttackOnStokes.Bridges.EH04

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  arc : Set ℝ
  charge : ℝ → ℝ
  primitive : ℝ → ℝ
  weight : ℝ → ℝ
  commutator : ℝ → ℝ
  approach : Filter ℝ
  base : ℝ

variable (ctx : Context)

/-- Construct a primitive with a divergent charge at zero. Inputs: log_radius_hasDerivAt. -/
def step1 : Prop :=
  Filter.Tendsto ctx.primitive (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop

/-- Integrate the signed observable flux on a compact admitted segment. Inputs: S1,
log_radius_hasDerivAt. -/
def step2 : Prop :=
  ∀ a b, Set.uIcc a b ⊆ ctx.arc → (∫ t in a..b, -ctx.commutator t / ctx.weight (ctx.charge t)) =
    ctx.primitive (ctx.charge b) - ctx.primitive (ctx.charge a)

/-- Pass to the oriented endpoint. Inputs: S2. -/
def step3 : Prop :=
  Filter.Tendsto (fun b => ∫ t in ctx.base..b, -ctx.commutator t / ctx.weight (ctx.charge t))
    ctx.approach Filter.atTop

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step2 ctx ∧ Filter.Tendsto (fun b => ∫ t in ctx.base..b, -ctx.commutator t / ctx.weight
    (ctx.charge t)) ctx.approach Filter.atTop

open Set Filter
open scoped NNReal

private theorem acCompose {q F : ℝ → ℝ} {a b : ℝ}
    (hq : AbsolutelyContinuousOnInterval q a b) {K : ℝ≥0}
    (hF : LipschitzOnWith K F (q '' uIcc a b)) : AbsolutelyContinuousOnInterval (F ∘ q) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hq ⊢
  intro ε hε
  obtain ⟨δ,hδ,small⟩ := hq (ε / (K+1)) (by positivity)
  refine ⟨δ,hδ,fun I hI hlen => ?_⟩
  have bound := small I hI hlen
  calc
    _ ≤ ∑ j ∈ Finset.range I.1, (K:ℝ) * dist (q (I.2 j).1) (q (I.2 j).2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hF.dist_le_mul _ (mem_image_of_mem _ (hI.1 j hj).1) _ (mem_image_of_mem _ (hI.1 j hj).2)
    _ = (K:ℝ) * _ := (Finset.mul_sum ..).symm
    _ ≤ ((K:ℝ)+1) * (∑ j ∈ Finset.range I.1, dist (q (I.2 j).1) (q (I.2 j).2)) := by gcongr; linarith
    _ < ((K:ℝ)+1) * (ε / (K+1)) := mul_lt_mul_of_pos_left bound (by positivity)
    _ = ε := by field

/-- Almost every point of any level set is an accumulation point of that set;
a countable set of band junctions can therefore be handled simultaneously. -/
private theorem levels_ae (q : ℝ → ℝ) (bad : Set ℝ) (hb : bad.Countable) :
    ∀ᵐ t : ℝ, ∀ v ∈ bad, q t = v → UniqueDiffWithinAt ℝ {r | q r = v} t := by
  apply (ae_ball_iff hb).2
  intro v _
  let s := {r | q r = v}
  have null := (countable_setOfPred_isolated_right_within (s := s)).measure_zero volume
  have outside : ∀ᵐ t : ℝ, ¬ (t ∈ s ∧ 𝓝[s ∩ Ioi t] t = ⊥) := by simpa only [ae_iff, not_not] using null
  filter_upwards [outside] with t ht htq
  have hn : (𝓝[s ∩ Ioi t] t).NeBot := ⟨fun h => ht ⟨htq,h⟩⟩
  apply AccPt.uniqueDiffWithinAt
  apply accPt_iff_nhds.mpr
  intro U hU
  obtain ⟨r, hrU, hrs⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hU) (self_mem_nhdsWithin : s ∩ Ioi t ∈ 𝓝[s ∩ Ioi t] t))
  exact ⟨r, ⟨hrU,hrs.1⟩, hrs.2.ne'⟩

private theorem onLevel {f : ℝ → ℝ} {t v : ℝ} {s : Set ℝ}
    (hu : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (h : ∀ x ∈ s, f x = v)
    (df : DifferentiableAt ℝ f t) : deriv f t = 0 := by
  have zero : HasDerivWithinAt f 0 s t :=
    (hasDerivAt_const t v).hasDerivWithinAt.congr_of_mem h ht
  exact (df.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (zero.derivWithin hu)

/-- The chain rule for a locally Lipschitz primitive with countably many band
junctions. The charge need not be monotone on the compact segment. -/
private theorem bandChain {a b : ℝ} {q F g : ℝ → ℝ}
    (hq : AbsolutelyContinuousOnInterval q a b) {K : ℝ≥0}
    (lip : LipschitzOnWith K F (q '' uIcc a b)) (bad : Set ℝ) (count : bad.Countable)
    (smooth : ∀ x ∈ q '' uIcc a b, x ∉ bad → HasDerivAt F (-g x) x) :
    (∫ t in a..b, -deriv q t * g (q t)) = F (q b) - F (q a) := by
  have H := acCompose hq lip
  refine Eq.trans ?_ H.integral_deriv_eq_sub
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hq.ae_differentiableAt,H.ae_differentiableAt,levels_ae q bad count] with t dq df levels ht
  have ht' := uIoc_subset_uIcc ht
  by_cases hb : q t ∈ bad
  · have u := levels (q t) hb rfl
    have z := onLevel u rfl (fun x hx => (show q x = q t from hx)) (dq ht')
    have zf : deriv (F ∘ q) t = 0 := onLevel u rfl (fun x hx => congrArg F (show q x = q t from hx)) (df ht')
    rw [z,zf]; ring
  · have deriv := ((smooth _ (mem_image_of_mem q ht') hb).comp t (dq ht').hasDerivAt).deriv
    rw [deriv]; ring

/-- The oriented Osgood primitive. -/
noncomputable def osgoodPrimitive (g : ℝ → ℝ) (v : ℝ) : ℝ := ∫ x in v..1, g x

private theorem primitiveLip {q g : ℝ → ℝ} {a b : ℝ}
    (hq : ContinuousOn q (uIcc a b)) (pos : ∀ t ∈ uIcc a b, 0 < q t)
    (integ : ∀ l h : ℝ, 0 < l → 0 < h → IntervalIntegrable g volume l h)
    (bounded : ∀ l h : ℝ, 0 < l → ∃ K : ℝ≥0, ∀ x ∈ Icc l h, |g x| ≤ K) :
    ∃ K : ℝ≥0, LipschitzOnWith K (osgoodPrimitive g) (q '' uIcc a b) := by
  obtain ⟨l,hl,minq⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hq
  obtain ⟨h,hh,maxq⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hq
  obtain ⟨K,hK⟩ := bounded (q l) (q h) (pos l hl)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  rw [Real.dist_eq,Real.dist_eq]
  have sub : osgoodPrimitive g (q s) - osgoodPrimitive g (q t) = ∫ r in q s..q t, g r :=
    sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals
      (integ _ _ (pos s hs) (pos t ht)) (integ _ _ (pos t ht) one_pos)).symm
  rw [sub,abs_sub_comm (q s) (q t)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const (f := g)
  intro r hr
  apply hK
  have hh' := uIoc_subset_uIcc hr
  exact ⟨(le_min (minq hs) (minq ht)).trans hh'.1, hh'.2.trans (max_le (maxq hs) (maxq ht))⟩

/-- The reciprocal weight on the interior of a logarithmic band deposits its
prescribed entire charge. Values at either junction do not affect the integral. -/
theorem logarithmicBandCharge {l h c : ℝ} (hl : 0 < l) (hlt : l < h)
    (g : ℝ → ℝ) (band : ∀ x ∈ Ioo l h, g x = (c / Real.log (h/l)) * x⁻¹) :
    (∫ x in l..h, g x) = c := by
  have eq : (∫ x in l..h, g x) = ∫ x in l..h, (c / Real.log (h/l)) * x⁻¹ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne h] with x hxh hx
    rw [uIoc_of_le hlt.le] at hx
    exact band x ⟨hx.1,lt_of_le_of_ne hx.2 hxh⟩
  rw [eq,intervalIntegral.integral_const_mul,integral_inv_of_pos hl (hl.trans hlt)]
  exact div_mul_cancel₀ _ (Real.log_pos ((one_lt_div hl).2 hlt)).ne'

/-- Divergent total charges at shrinking positive radii force divergence of
the primitive on the whole right neighbourhood of zero, including between bands. -/
private theorem towerLimit {g : ℝ → ℝ}
    (integ : ∀ l h : ℝ, 0 < l → 0 < h → IntervalIntegrable g volume l h)
    (hn : ∀ x > 0, 0 ≤ g x) (radius mass : ℕ → ℝ) (first : radius 0 = 1)
    (pos : ∀ n, 0 < radius n) (down : StrictAnti radius)
    (band : ∀ n x, x ∈ Ioo (radius (n+1)) (radius n) →
      g x = (mass n / Real.log (radius n / radius (n+1))) * x⁻¹)
    (sum : Tendsto (fun n => ∑ j ∈ Finset.range n, mass j) atTop atTop) :
    Tendsto (osgoodPrimitive g) (𝓝[>] 0) atTop := by
  have total (n : ℕ) : osgoodPrimitive g (radius n) = ∑ j ∈ Finset.range n, mass j := by
    induction n with
    | zero => simp [first,osgoodPrimitive]
    | succ n ih =>
      rw [Finset.sum_range_succ,← ih,add_comm (osgoodPrimitive g (radius n)) (mass n)]
      unfold osgoodPrimitive
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (integ _ _ (pos (n+1)) (pos n)) (integ _ _ (pos n) one_pos)]
      rw [logarithmicBandCharge (pos (n+1)) (down (Nat.lt_succ_self n)) g (band n)]
  apply tendsto_atTop.2
  intro M
  obtain ⟨n,hM⟩ := (sum.eventually_ge_atTop M).exists
  have near : ∀ᶠ x in 𝓝[>] (0:ℝ), x < radius n := nhdsWithin_le_nhds (Iio_mem_nhds (pos n))
  filter_upwards [near,self_mem_nhdsWithin] with x hx hx0
  have z : 0 ≤ ∫ t in x..radius n, g t := intervalIntegral.integral_nonneg hx.le (fun t ht => hn t (lt_of_lt_of_le hx0 ht.1))
  have add := intervalIntegral.integral_add_adjacent_intervals (integ _ _ hx0 (pos n)) (integ _ _ (pos n) one_pos)
  change M ≤ ∫ t in x..1, g t
  rw [← add]
  exact ((total n) ▸ hM).trans (le_add_of_nonneg_left z)

/-- For either orientation take the limit of proper oriented integrals, with
the charge and commutator on the same amplitude arc. Countably many jumps of
the reciprocal band weight are allowed. -/
theorem ofLogarithmicBands (arc : Set ℝ) (q φ comm : ℝ → ℝ) (L : Filter ℝ) (base : ℝ)
    (pos : ∀ t ∈ arc, 0 < q t)
    (ac : ∀ a b, uIcc a b ⊆ arc → AbsolutelyContinuousOnInterval q a b)
    (ehrenfest : ∀ t ∈ arc, HasDerivAt q (comm t) t)
    (proper : ∀ᶠ b in L, uIcc base b ⊆ arc) (endpoint : Tendsto q L (𝓝[>] 0))
    (meas : Measurable (fun x => (φ x)⁻¹))
    (nonneg : ∀ x > 0, 0 ≤ (φ x)⁻¹)
    (integ : ∀ l h : ℝ, 0 < l → 0 < h → IntervalIntegrable (fun x => (φ x)⁻¹) volume l h)
    (bounded : ∀ l h : ℝ, 0 < l → ∃ K : ℝ≥0, ∀ x ∈ Icc l h, |(φ x)⁻¹| ≤ K)
    (bad : Set ℝ) (count : bad.Countable)
    (cont : ∀ x > 0, x ∉ bad → ContinuousAt (fun r => (φ r)⁻¹) x)
    (radius mass : ℕ → ℝ) (first : radius 0 = 1) (rpos : ∀ n, 0 < radius n)
    (down : StrictAnti radius)
    (band : ∀ n x, x ∈ Ioo (radius (n+1)) (radius n) →
      (φ x)⁻¹ = (mass n / Real.log (radius n / radius (n+1))) * x⁻¹)
    (sum : Tendsto (fun n => ∑ j ∈ Finset.range n, mass j) atTop atTop) :
    let ctx : Context := ⟨arc,q,osgoodPrimitive (fun x => (φ x)⁻¹),φ,comm,L,base⟩
    step1 ctx ∧ conclusion ctx := by
  let g := fun x => (φ x)⁻¹
  let ctx : Context := ⟨arc,q,osgoodPrimitive g,φ,comm,L,base⟩
  have limit := towerLimit integ nonneg radius mass first rpos down band sum
  have identity : step2 ctx := by
    intro a b hab
    obtain ⟨K,hK⟩ := primitiveLip (ac a b hab).continuousOn (fun x hx => pos x (hab hx)) integ bounded
    have chain := bandChain (g := g) (ac a b hab) hK bad count (by
      rintro x ⟨t,ht,rfl⟩ good
      exact intervalIntegral.integral_hasDerivAt_left (integ _ _ (pos t (hab ht)) one_pos)
        (meas.stronglyMeasurable.stronglyMeasurableAtFilter) (cont _ (pos t (hab ht)) good))
    refine Eq.trans (intervalIntegral.integral_congr fun t ht => ?_) chain
    change -comm t / φ (q t) = -deriv q t * (φ (q t))⁻¹
    rw [(ehrenfest t (hab ht)).deriv,div_eq_mul_inv]
  refine ⟨limit,identity,?_⟩
  apply tendsto_atTop.2
  intro M
  have large := (limit.comp endpoint).eventually_ge_atTop (M + osgoodPrimitive g (q base))
  filter_upwards [proper,large] with b hb hbig
  change M ≤ ∫ t in base..b, -comm t / φ (q t)
  rw [identity base b hb]
  exact le_sub_iff_add_le.mpr hbig

end

end AttackOnStokes.Bridges.EH04
