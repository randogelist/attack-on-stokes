import Spine.Bridges.O5_MixedNormLimit
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # O5: symmetric translation regularization

Construct a concrete normalized smooth even bump of radius 1/(N+1),
and use a Bochner average of the spatial translations in Lp. The
operator is a contraction and converges strongly to the identity.
On a Hilbert space the symmetry of translation adjoints and evenness
of the bump give self-adjointness. Squaring the regularizer retains
strong convergence. The time lift is by the actual Bochner Lp map.

The translation parameter can be the Euclidean cover of the torus:
q : P ->+ G is the quotient homomorphism, or the identity on R^d.
The Lp representation is built from measure-preserving translation,
not supplied as an arbitrary sequence of approximants.

Remaining native obligations: the concrete quotient/Haar adapters,
physical weak derivative commutation and smoothing, extension of
compact solenoidal tests to regularized tests on R^d, and the PDE
cross-balance. This file is source preparation, not a work pass.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

noncomputable section

section Bump

variable (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]

def shrinkingBump (N : ℕ) : ContDiffBump (0 : P) where
  rIn := 1 / (2 * ((N : ℝ) + 1))
  rOut := 1 / ((N : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < (N : ℝ) + 1 := by positivity
    apply (div_lt_div_iff₀ (by positivity : 0 < 2 * ((N : ℝ) + 1)) h).2
    linarith

theorem shrinkingBump_radius_tendsto :
    Tendsto (fun N => (shrinkingBump P N).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

end Bump

section Average

variable {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [HasContDiffBump P] [MeasurableSpace P] [BorelSpace P]
    (m : Measure P) [IsLocallyFiniteMeasure m] [m.IsOpenPosMeasure]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : P → E →L[ℝ] E)
    (hT : ∀ x : E, Continuous (fun y => T y x))
    (hiso : ∀ y x, ‖T y x‖ = ‖x‖)

def bumpAverage (N : ℕ) (x : E) : E :=
  ∫ y, (shrinkingBump P N).normed m y • T y x ∂m

theorem bumpAverage_integrand (N : ℕ) (x : E) :
    Integrable (fun y => (shrinkingBump P N).normed m y • T y x) m := by
  apply (((shrinkingBump P N).integrable_normed (μ:=m)).mul_const ‖x‖).mono'
    (((shrinkingBump P N).continuous_normed (μ:=m)).smul (hT x)).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [norm_smul,Real.norm_of_nonneg ((shrinkingBump P N).nonneg_normed y),hiso]

theorem bumpAverage_norm_le (N : ℕ) (x : E) :
    ‖bumpAverage m T N x‖ ≤ ‖x‖ := by
  unfold bumpAverage
  have H := norm_integral_le_of_norm_le
    (((shrinkingBump P N).integrable_normed (μ:=m)).mul_const ‖x‖)
    (Eventually.of_forall fun y => by
      rw [norm_smul,Real.norm_of_nonneg ((shrinkingBump P N).nonneg_normed y),hiso])
  rwa [integral_mul_const,(shrinkingBump P N).integral_normed,one_mul] at H

/-- A genuine continuous linear contraction, not a pointwise
representative of an Lp class. -/
def bumpAverageL (N : ℕ) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := bumpAverage m T N
      map_add' := fun x z => by
        unfold bumpAverage
        simp_rw [map_add,smul_add]
        exact integral_add
          (bumpAverage_integrand m T hT hiso N x)
          (bumpAverage_integrand m T hT hiso N z)
      map_smul' := fun c x => by
        unfold bumpAverage
        simp only [map_smul,RingHom.id_apply]
        calc
          _ = ∫ y, c • ((shrinkingBump P N).normed m y • T y x) ∂m := by
            apply integral_congr_ae
            exact Eventually.of_forall fun y => smul_comm _ _ _
          _ = _ := integral_smul c _ }
    1 (fun x => by simpa only [one_mul] using bumpAverage_norm_le m T hiso N x)

theorem bumpAverageL_apply (N : ℕ) (x : E) :
    bumpAverageL m T hT hiso N x = bumpAverage m T N x := rfl

theorem bumpAverageL_norm_le (N : ℕ) :
    ‖bumpAverageL m T hT hiso N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Quantitative approximation controlled by the local translation
modulus on the actual bump support. -/
theorem bumpAverage_error_le (N : ℕ) (x : E) (ε : ℝ) (hε : 0 ≤ ε)
    (hlocal : ∀ y ∈ Metric.ball (0 : P) (shrinkingBump P N).rOut,
      ‖T y x-x‖ ≤ ε) :
    ‖bumpAverage m T N x-x‖ ≤ ε := by
  let f := shrinkingBump P N
  have he : bumpAverage m T N x-x =
      ∫ y, f.normed m y • (T y x-x) ∂m := by
    unfold bumpAverage
    calc
      _ = (∫ y, f.normed m y • T y x ∂m) -
          (∫ y, f.normed m y • x ∂m) := by
        rw [f.integral_normed_smul m x]
      _ = _ := by
        rw [← integral_sub (bumpAverage_integrand m T hT hiso N x)
          ((f.integrable_normed (μ:=m)).smul_const x)]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => (smul_sub _ _ _).symm
  rw [he]
  have H := norm_integral_le_of_norm_le
    ((f.integrable_normed (μ:=m)).mul_const ε)
    (Eventually.of_forall fun y => by
      rw [norm_smul,Real.norm_of_nonneg (f.nonneg_normed y)]
      by_cases hy : y ∈ Metric.ball (0:P) f.rOut
      · exact mul_le_mul_of_nonneg_left (hlocal y hy) (f.nonneg_normed y)
      · have hz : f.normed m y = 0 := by
          by_contra hn
          exact hy (f.support_normed_eq (μ:=m) ▸
            (show y ∈ Function.support (f.normed m) from hn))
        simp [hz])
  rwa [integral_mul_const,f.integral_normed,one_mul] at H

theorem bumpAverage_strong_tendsto (hzero : ∀ x : E, T 0 x = x) (x : E) :
    Tendsto (fun N => bumpAverageL m T hT hiso N x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hloc⟩ := Metric.continuousAt_iff.mp
    (hT x).continuousAt (ε/2) (by positivity)
  have ht := (shrinkingBump_radius_tendsto P).eventually (Iio_mem_nhds hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  refine ⟨N,fun n hn => ?_⟩
  have he := bumpAverage_error_le m T hT hiso n x (ε/2) (by positivity)
    (fun y hy => by
      have hh := hloc ((Metric.mem_ball.mp hy).trans (hN n hn))
      rw [dist_eq_norm,hzero] at hh
      exact hh.le)
  rw [dist_eq_norm,bumpAverageL_apply]
  exact he.trans_lt (by linarith)

/-- A bounded spatial operator commuting with translations commutes
with their smooth average. Weak gradients may use this on the
closed derivative graph, rather than treating differentiation as
a bounded operator on all L² fields. -/
theorem bumpAverage_commutes {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (U : P → F →L[ℝ] F) (L : E →L[ℝ] F)
    (hcomm : ∀ y x,L (T y x) = U y (L x))
    (N : ℕ) (x : E) :
    L (bumpAverage m T N x) = bumpAverage m U N (L x) := by
  unfold bumpAverage
  rw [← L.integral_comp_comm (bumpAverage_integrand m T hT hiso N x)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by rw [map_smul,hcomm]

end Average

section Symmetry

variable {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [HasContDiffBump P] [MeasurableSpace P] [BorelSpace P]
    (m : Measure P) [IsLocallyFiniteMeasure m] [m.IsOpenPosMeasure]
    [IsNegInvariant m]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : P → E →L[ℝ] E)
    (hT : ∀ x : E, Continuous (fun y => T y x))
    (hiso : ∀ y x, ‖T y x‖ = ‖x‖)
    (hadj : ∀ y x z, ⟪T y x,z⟫_ℝ = ⟪x,T (-y) z⟫_ℝ)

/-- The even bump and inversion invariance give exact self-adjointness.
No assumption of idempotence of the smoother is needed. -/
theorem bumpAverage_symmetric (N : ℕ) (x z : E) :
    ⟪bumpAverage m T N x,z⟫_ℝ = ⟪x,bumpAverage m T N z⟫_ℝ := by
  let f := shrinkingBump P N
  calc
    _ = ⟪z,bumpAverage m T N x⟫_ℝ := real_inner_comm _ _
    _ = ∫ y, ⟪z,f.normed m y • T y x⟫_ℝ ∂m :=
      (integral_inner (bumpAverage_integrand m T hT hiso N x) z).symm
    _ = ∫ y, ⟪f.normed m y • T y x,z⟫_ℝ ∂m :=
      integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
    _ = ∫ y, ⟪x,f.normed m (-y) • T (-y) z⟫_ℝ ∂m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        rw [real_inner_smul_left,real_inner_smul_right,hadj,f.normed_neg]
    _ = ∫ y, ⟪x,f.normed m y • T y z⟫_ℝ ∂m :=
      integral_neg_eq_self _ m
    _ = _ := integral_inner (bumpAverage_integrand m T hT hiso N z) x

theorem bumpAverage_cross_pairing (N : ℕ) (x z : E) :
    ⟪bumpAverage m T N x,bumpAverage m T N z⟫_ℝ =
      ⟪x,bumpAverage m T N (bumpAverage m T N z)⟫_ℝ :=
  bumpAverage_symmetric m T hT hiso hadj N x (bumpAverage m T N z)

end Symmetry

/-- A uniformly bounded approximate identity stays strongly
convergent after squaring, which is the operator appearing in
the cross-testing identity for two equally regularized paths. -/
theorem square_strong_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (R : ℕ → E →L[ℝ] E)
    (K : ℝ) (hK : 0 ≤ K) (hR : ∀ n, ‖R n‖ ≤ K)
    (hlim : ∀ x : E, Tendsto (fun n => R n x) atTop (𝓝 x)) (x : E) :
    Tendsto (fun n => R n (R n x)) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hlim x)
    (ε/(K+1)) (div_pos hε (by linarith))
  refine ⟨N,fun n hn => ?_⟩
  have he : ‖R n x-x‖ < ε/(K+1) := by simpa [dist_eq_norm] using hN n hn
  rw [dist_eq_norm]
  calc
    _ = ‖R n (R n x-x)+(R n x-x)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖R n (R n x-x)‖+‖R n x-x‖ := norm_add_le _ _
    _ ≤ K*‖R n x-x‖+‖R n x-x‖ :=
      add_le_add_right (((R n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hR n) (norm_nonneg _))) _
    _ = (K+1)*‖R n x-x‖ := by ring
    _ < ε := by
      have hh := (lt_div_iff₀ (show 0 < K+1 by linarith)).mp he
      simpa only [mul_comm] using hh

section PhysicalTranslation

variable {P G E : Type*} [TopologicalSpace P] [AddCommGroup P]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [R1Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (μ : Measure G) [IsAddLeftInvariant μ]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q : P →+ G) (hq : Continuous q)

/-- Translation on the original physical Lp. q is the quotient map
for the torus or identity for Euclidean space. -/
def physicalTranslation (y : P) : Lp E p μ →L[ℝ] Lp E p μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : G => q y+x)
    (measurePreserving_add_left μ (q y))).toContinuousLinearMap

theorem physicalTranslation_norm (y : P) (u : Lp E p μ) :
    ‖physicalTranslation μ p q y u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : G => q y+x)
    (measurePreserving_add_left μ (q y))).norm_map u

theorem physicalTranslation_zero (u : Lp E p μ) :
    physicalTranslation μ p q 0 u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u
    (measurePreserving_add_left μ (q 0))] with x hx
  simpa only [Function.comp_apply,map_zero,zero_add] using hx

theorem physicalTranslation_continuous (hp : p ≠ ∞) (u : Lp E p μ) :
    Continuous (fun y => physicalTranslation μ p q y u) := by
  let g (y : P) : C(G,G) := ⟨fun x => q y+x,continuous_const.add continuous_id⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hq.comp continuous_fst).add continuous_snd
  exact continuous_const.compMeasurePreservingLp hg
    (fun y => measurePreserving_add_left μ (q y)) hp

end PhysicalTranslation

section PhysicalAdjoint

variable {P G E : Type*} [TopologicalSpace P] [AddCommGroup P]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [R1Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (μ : Measure G) [IsAddLeftInvariant μ]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : P →+ G)

theorem physicalTranslation_inverse (y : P) (u : Lp E 2 μ) :
    physicalTranslation μ 2 q y (physicalTranslation μ 2 q (-y) u) = u := by
  let f : G → G := fun x => q (-y)+x
  let g : G → G := fun x => q y+x
  have hf : MeasurePreserving f μ μ := measurePreserving_add_left μ _
  have hg : MeasurePreserving g μ μ := measurePreserving_add_left μ _
  have hfg : f ∘ g = id := by
    funext x
    simp [f,g,Function.comp_def,← add_assoc]
  change Lp.compMeasurePreserving g hg (Lp.compMeasurePreserving f hf u) = u
  rw [← Lp.compMeasurePreserving_comp_apply u hf hg]
  simp [hfg]

/-- At p=2 the inverse spatial translation is precisely the adjoint. -/
theorem physicalTranslation_inner (y : P) (u v : Lp E 2 μ) :
    ⟪physicalTranslation μ 2 q y u,v⟫_ℝ =
      ⟪u,physicalTranslation μ 2 q (-y) v⟫_ℝ := by
  let L : Lp E 2 μ →ₗᵢ[ℝ] Lp E 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun x : G => q y+x)
      (measurePreserving_add_left μ (q y))
  have h := L.inner_map_map u (physicalTranslation μ 2 q (-y) v)
  change ⟪physicalTranslation μ 2 q y u,
    physicalTranslation μ 2 q y (physicalTranslation μ 2 q (-y) v)⟫_ℝ = _ at h
  simpa only [physicalTranslation_inverse] using h

end PhysicalAdjoint

section TimeLift

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace A] (τ : Measure A) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A uniformly bounded strongly convergent family on the spatial
Banach space converges on every finite-exponent Bochner time space. -/
theorem strong_tendsto_compLpL (hp : p ≠ ∞)
    (R : ℕ → E →L[ℝ] E) (K : ℝ) (hK : 0 ≤ K)
    (hR : ∀ n, ‖R n‖ ≤ K)
    (hlim : ∀ x : E,Tendsto (fun n => R n x) atTop (𝓝 x))
    (u : Lp E p τ) :
    Tendsto (fun n => (R n).compLpL p τ u) atTop (𝓝 u) := by
  let f (n : ℕ) (t : A) := ‖R n (u t)-u t‖ₑ ^ p.toReal
  let major (t : A) := (ENNReal.ofReal (K+1)) ^ p.toReal * ‖u t‖ₑ ^ p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmaj : (∫⁻ t,major t ∂τ) ≠ ⊤ := by
    unfold major
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpos.le ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hpos.le ENNReal.ofReal_ne_top)
      ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp).mp
        (Lp.eLpNorm_lt_top u)).ne
  have hm (n : ℕ) : AEMeasurable (f n) τ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (((R n).continuous.comp_aestronglyMeasurable u.aestronglyMeasurable).sub
        u.aestronglyMeasurable).enorm.aemeasurable
  have hb (n : ℕ) : f n ≤ᵐ[τ] major := by
    apply Eventually.of_forall
    intro t
    have h : ‖R n (u t)-u t‖ ≤ (K+1)*‖u t‖ := by
      calc
        _ ≤ ‖R n (u t)‖+‖u t‖ := norm_sub_le _ _
        _ ≤ K*‖u t‖+‖u t‖ := add_le_add_right
          (((R n).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hR n) (norm_nonneg _))) _
        _ = _ := by ring
    have he : ‖R n (u t)-u t‖ₑ ≤ ENNReal.ofReal (K+1)*‖u t‖ₑ := by
      simp only [← ofReal_norm,← ENNReal.ofReal_mul (by linarith : 0 ≤ K+1)]
      exact ENNReal.ofReal_le_ofReal h
    unfold f major
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
    exact ENNReal.rpow_le_rpow he hpos.le
  have hz : ∀ᵐ t ∂τ,Tendsto (fun n => f n t) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro t
    have h := (continuous_enorm.tendsto (0:E)).comp
      (show Tendsto (fun n => R n (u t)-u t) atTop (𝓝 0) by
        simpa using (hlim (u t)).sub tendsto_const_nhds)
    simpa only [f,Function.comp_def,enorm_zero,ENNReal.zero_rpow_of_pos hpos] using
      ((ENNReal.continuous_rpow_const (y:=p.toReal)).tendsto 0).comp h
  have hI := tendsto_lintegral_of_dominated_convergence' major hm hb hmaj hz
  have hI0 : Tendsto (fun n => ∫⁻ t,f n t ∂τ) atTop (𝓝 0) := by simpa using hI
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  have H := ((ENNReal.continuous_rpow_const (y:=1/p.toReal)).tendsto 0).comp hI0
  have H0 : Tendsto (fun n => (∫⁻ t,f n t ∂τ) ^ (1/p.toReal)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos)] using H
  apply H0.congr'
  apply Eventually.of_forall
  intro n
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [(R n).coeFn_compLpL u] with t ht
  simp [f,Pi.sub_apply,ht]

end TimeLift

#check @bumpAverage_symmetric
#check @square_strong_tendsto
#check @bumpAverage_strong_tendsto
#check @physicalTranslation_inner
#check @physicalTranslation_continuous
#check @strong_tendsto_compLpL

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
