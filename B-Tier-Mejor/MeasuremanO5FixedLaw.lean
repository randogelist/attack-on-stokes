import MeasuremanPeriodicData
import MeasuremanEuclideanProbability
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Compactness.SigmaCompact

/-! # O5 fixed laws on the actual native smooth data cores

This module uses the original periodic smooth code and the original
solenoidal Schwartz kernel. The independent standard coordinate law,
scalar Gaussian limit and dense-synthesis full support are supplied by
the existing Measureman modules.

The periodic proof adds the compact-open, all-order jet convergence
needed to construct a Gaussian directly on the native smooth code in
each dimension. The Euclidean proof reuses the established Schwartz
series. Neither result assumes NSE existence, regularity or coverage.

The dense-sequence law is an existence supply, not a replacement of
the registered transverse Fourier covariance. In particular T3 continues
to use StrongMeasureman.TorusGaussian.fieldLaw. Matching the prescribed
Fourier covariance in other dimensions remains a separate adapter.
This is source preparation; no new native work pass is claimed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Measureman.O5

open Set Filter MeasureTheory ProbabilityTheory ModifiedNSE Topology
open scoped ENNReal NNReal Topology SchwartzMap BigOperators

noncomputable section

/-- A genuinely compact-open sum, with a summable majorant which need
only dominate the terms eventually on each compact set. -/
private theorem summable_compactOpen {A B : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A]
    [NormedAddCommGroup B] [CompleteSpace B]
    (f : ℕ → C(A,B)) (b : ℕ → ℝ) (hb : Summable b)
    (bound : ∀ K : Set A, IsCompact K →
      ∀ᶠ j in atTop, ∀ x ∈ K, ‖f j x‖ ≤ b j) :
    Summable f := by
  let g (x : A) := ∑' j, f j x
  have hlim (K : Set A) (hK : IsCompact K) :
      TendstoUniformlyOn (fun s : Finset ℕ => fun x => ∑ j ∈ s, f j x)
        g atTop K := by
    apply tendstoUniformlyOn_tsum_of_cofinite_eventually hb
    simpa only [Nat.cofinite_eq_atTop] using bound K hK
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨K, hKn, hK⟩ := exists_compact_mem_nhds x
    have H : ContinuousOn g K := (hlim K hK).continuousOn
      (Frequently.of_forall fun s => continuousOn_finsetSum _ fun j _ =>
        (f j).continuous.continuousOn)
    exact (H x (mem_of_mem_nhds hKn)).continuousAt hKn
  let G : C(A,B) := ⟨g, hc⟩
  refine ⟨G, ?_⟩
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  simpa only [ContinuousMap.coe_sum, Finset.sum_apply, G] using hlim K hK

/-- Supremum norm of the restriction to a compact set. -/
private def compactNorm {A B : Type*} [TopologicalSpace A] [NormedAddCommGroup B]
    (K : Set A) (hK : IsCompact K) (f : C(A,B)) : ℝ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ‖f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(K,A))‖

private theorem compactNorm_nonneg {A B : Type*} [TopologicalSpace A]
    [NormedAddCommGroup B] (K : Set A) (hK : IsCompact K) (f : C(A,B)) :
    0 ≤ compactNorm K hK f := by
  unfold compactNorm
  exact norm_nonneg _

private theorem norm_le_compactNorm {A B : Type*} [TopologicalSpace A]
    [NormedAddCommGroup B] (K : Set A) (hK : IsCompact K) (f : C(A,B))
    {x : A} (hx : x ∈ K) : ‖f x‖ ≤ compactNorm K hK f := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ContinuousMap.norm_coe_le_norm
    (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(K,A))) ⟨x,hx⟩

private abbrev Code (d : ℕ) := periodicSmoothData d

private def exhaust (d : ℕ) : CompactExhaustion (Periodic.Space d) :=
  CompactExhaustion.choice _

/-- At stage j control the physical field, the lift, and every jet
through order j on the jth compact exhaustion set. -/
private def periodicSize (d : ℕ) (v : ℕ → Code d) (j : ℕ) : ℝ :=
  ‖(v j).val.1‖ +
    compactNorm (exhaust d j) ((exhaust d).isCompact j) (v j).val.2.1 +
    ∑ n ∈ Finset.range (j+1),
      compactNorm (exhaust d j) ((exhaust d).isCompact j) ((v j).val.2.2 n)

private theorem periodicSize_nonneg (d : ℕ) (v : ℕ → Code d) (j : ℕ) :
    0 ≤ periodicSize d v j := by
  unfold periodicSize
  exact add_nonneg
    (add_nonneg (norm_nonneg _) (compactNorm_nonneg _ _ _))
    (Finset.sum_nonneg fun _ _ => compactNorm_nonneg _ _ _)

private def periodicWeight (d : ℕ) (v : ℕ → Code d) (j : ℕ) : ℝ :=
  (1/2 : ℝ)^j / (1 + periodicSize d v j)

private theorem periodicWeight_pos (d : ℕ) (v : ℕ → Code d) (j : ℕ) :
    0 < periodicWeight d v j :=
  div_pos (by positivity) (by linarith [periodicSize_nonneg d v j])

private theorem weighted_norm_bound (d : ℕ) (v : ℕ → Code d) (j : ℕ)
    (ω x : ℝ) (hx : x ≤ periodicSize d v j) :
    ‖periodicWeight d v j * ω‖ * x ≤ (1/2 : ℝ)^j * |ω| := by
  have hd : 0 < 1 + periodicSize d v j := by
    linarith [periodicSize_nonneg d v j]
  have h : periodicWeight d v j * x ≤ (1/2 : ℝ)^j := by
    unfold periodicWeight
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) _))
  rw [norm_mul, Real.norm_of_nonneg (periodicWeight_pos d v j).le,
    Real.norm_eq_abs]
  calc
    _ = (periodicWeight d v j * x) * |ω| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem summable_normalMajorant (ω : ℕ → ℝ)
    (hω : ω ∈ summableCoordinates) :
    Summable (fun j => (1/2 : ℝ)^j * |ω j|) := by
  change Summable (fun j => (1/2 : ℝ≥0)^j * ‖ω j‖₊) at hω
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs] using NNReal.summable_coe.mpr hω

/-- All components of the original closed smooth code converge at once;
the solenoidal and mean-zero identities survive because the code is a
closed submodule. No projection onto a different initial datum is used. -/
theorem periodic_series_summable (d : ℕ) (v : ℕ → Code d)
    (ω : ℕ → ℝ) (hω : ω ∈ summableCoordinates) :
    Summable (fun j => (periodicWeight d v j * ω j) • v j) := by
  let f (j : ℕ) : Code d := (periodicWeight d v j * ω j) • v j
  let b (j : ℕ) : ℝ := (1/2 : ℝ)^j * |ω j|
  have hb : Summable b := summable_normalMajorant ω hω
  have H1 : Summable (fun j => (f j).val.1) := by
    apply summable_compactOpen _ b hb
    intro K _
    apply Eventually.of_forall
    intro j x _
    have hx : ‖(v j).val.1 x‖ ≤ periodicSize d v j := by
      apply ((v j).val.1.norm_coe_le_norm x).trans
      unfold periodicSize
      have h := compactNorm_nonneg (exhaust d j) ((exhaust d).isCompact j) (v j).val.2.1
      have hs : 0 ≤ ∑ n ∈ Finset.range (j+1),
          compactNorm (exhaust d j) ((exhaust d).isCompact j) ((v j).val.2.2 n) :=
        Finset.sum_nonneg fun _ _ => compactNorm_nonneg _ _ _
      linarith
    change ‖(periodicWeight d v j * ω j) • (v j).val.1 x‖ ≤ b j
    rw [norm_smul]
    exact weighted_norm_bound d v j (ω j) _ hx
  have H2 : Summable (fun j => (f j).val.2.1) := by
    apply summable_compactOpen _ b hb
    intro K hK
    obtain ⟨m, hm⟩ := (exhaust d).exists_superset_of_isCompact hK
    filter_upwards [eventually_ge_atTop m] with j hj x hx
    have he := norm_le_compactNorm (exhaust d j) ((exhaust d).isCompact j)
      (v j).val.2.1 ((exhaust d).subset hj (hm hx))
    have hx' : ‖(v j).val.2.1 x‖ ≤ periodicSize d v j := by
      apply he.trans
      unfold periodicSize
      have hs : 0 ≤ ∑ n ∈ Finset.range (j+1),
          compactNorm (exhaust d j) ((exhaust d).isCompact j) ((v j).val.2.2 n) :=
        Finset.sum_nonneg fun _ _ => compactNorm_nonneg _ _ _
      linarith [norm_nonneg (v j).val.1]
    change ‖(periodicWeight d v j * ω j) • (v j).val.2.1 x‖ ≤ b j
    rw [norm_smul]
    exact weighted_norm_bound d v j (ω j) _ hx'
  have H3 (n : ℕ) : Summable (fun j => (f j).val.2.2 n) := by
    apply summable_compactOpen _ b hb
    intro K hK
    obtain ⟨m, hm⟩ := (exhaust d).exists_superset_of_isCompact hK
    filter_upwards [eventually_ge_atTop (max m n)] with j hj x hx
    have hmj : m ≤ j := (le_max_left _ _).trans hj
    have hnj : n ≤ j := (le_max_right _ _).trans hj
    have he := norm_le_compactNorm (exhaust d j) ((exhaust d).isCompact j)
      ((v j).val.2.2 n) ((exhaust d).subset hmj (hm hx))
    have hs : compactNorm (exhaust d j) ((exhaust d).isCompact j) ((v j).val.2.2 n) ≤
        ∑ l ∈ Finset.range (j+1),
          compactNorm (exhaust d j) ((exhaust d).isCompact j) ((v j).val.2.2 l) :=
      Finset.single_le_sum (fun _ _ => compactNorm_nonneg _ _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hnj))
    have hx' : ‖(v j).val.2.2 n x‖ ≤ periodicSize d v j := by
      apply (he.trans hs).trans
      unfold periodicSize
      exact le_add_of_nonneg_left
        (add_nonneg (norm_nonneg _) (compactNorm_nonneg _ _ _))
    change ‖(periodicWeight d v j * ω j) • (v j).val.2.2 n x‖ ≤ b j
    rw [norm_smul]
    exact weighted_norm_bound d v j (ω j) _ hx'
  let jets := fun n => ∑' j, (f j).val.2.2 n
  have Hj : HasSum (fun j => (f j).val.2.2) jets := by
    apply tendsto_pi_nhds.mpr
    intro n
    simpa only [jets, HasSum, Finset.sum_apply] using (H3 n).hasSum
  have H := H1.hasSum.prodMk (H2.hasSum.prodMk Hj)
  let z : PeriodicDataCode d := (∑' j, (f j).val.1, ∑' j, (f j).val.2.1, jets)
  have Hz : HasSum (fun j => (f j).val) z := H
  have hmem : z ∈ periodicSmoothData d :=
    (isClosed_periodicSmoothData d).mem_of_tendsto Hz
      (Eventually.of_forall fun s => Submodule.sum_mem _ (fun j _ => (f j).property))
  refine ⟨⟨z,hmem⟩, tendsto_subtype_rng.mpr ?_⟩
  simpa only [HasSum, Submodule.coe_sum] using Hz

/-- The probability law and the coefficients are chosen before a PDE
viscosity or horizon is selected. -/
theorem exists_periodic_gaussian_law (d : ℕ) (v : ℕ → Code d) :
    letI := borel (Code d)
    ∃ (b : ℕ → ℝ) (S : (ℕ → ℝ) → Code d), (∀ j, 0 < b j) ∧ Measurable S ∧
      (∀ ω ∈ summableCoordinates, Tendsto (fun m => ∑ j ∈ Finset.range m,
        (b j * ω j) • v j) atTop (𝓝 (S ω))) ∧
      IsGaussian (standardCoordinateLaw.map S) ∧
      ∀ L : Code d →L[ℝ] ℝ, (standardCoordinateLaw.map S).map L =
        gaussianReal 0 (∑' j, (b j * L (v j))^2).toNNReal := by
  letI := borel (Code d)
  letI : BorelSpace (Code d) := ⟨rfl⟩
  letI : SecondCountableTopology (Code d) :=
    (inferInstance : PolishSpace (Code d)).toSecondCountableTopology
  let b := periodicWeight d v
  let S (ω : ℕ → ℝ) : Code d := ∑' j, (b j * ω j) • v j
  letI : MeasurableAdd₂ (Code d) := ⟨(show Continuous
    (fun p : Code d × Code d => p.1 + p.2) from
      continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd))).measurable⟩
  have hm : Measurable S := Measurable.tsum
    (fun j => (measurable_const.mul (measurable_pi_apply j)).smul measurable_const)
  have hs (ω : ℕ → ℝ) (hω : ω ∈ summableCoordinates) :
      Tendsto (fun m => ∑ j ∈ Finset.range m, (b j * ω j) • v j)
        atTop (𝓝 (S ω)) :=
    (periodic_series_summable d v ω hω).hasSum.tendsto_sum_nat
  exact ⟨b, S, periodicWeight_pos d v, hm, hs, gaussian_synthesis_law v b S hm hs⟩

/-- Shared nondegeneracy argument: full support forbids a nonzero
continuous linear observable from having zero Gaussian variance. -/
private theorem centered_of_fullSupport {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddCommGroup X] [Module ℝ X]
    (μ : Measure X) (hg : IsGaussian μ) (hop : μ.IsOpenPosMeasure)
    (hproj : ∀ L : X →L[ℝ] ℝ, ∃ V, μ.map L = gaussianReal 0 V) :
    CenteredFullSupportGaussian μ := by
  refine ⟨hg, hop, fun L => ?_⟩
  obtain ⟨V,hV⟩ := hproj L
  refine ⟨V,hV,fun hL => ?_⟩
  have hn : ∃ x, L x ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  let U := ({0}ᶜ : Set ℝ)
  have hopen : IsOpen U := isClosed_singleton.isOpen_compl
  have hpos := hop.open_pos (L ⁻¹' U) (hopen.preimage L.continuous) hn
  apply pos_iff_ne_zero.mpr
  intro he
  apply hpos
  rw [← Measure.map_apply L.continuous.measurable hopen.measurableSet, hV, he]
  simp [U]

/-- Concrete existence supply on the original smooth mean-zero
solenoidal torus code. It does NOT select a new prescribed MMSM law. -/
theorem GGH_FIXED_NATIVE_PERIODIC_GAUSSIAN (d : ℕ) :
    letI := borel (Code d)
    ∃ μ : Measure (Code d), CenteredFullSupportGaussian μ := by
  letI := borel (Code d)
  letI : BorelSpace (Code d) := ⟨rfl⟩
  letI : SecondCountableTopology (Code d) :=
    (inferInstance : PolishSpace (Code d)).toSecondCountableTopology
  let v := TopologicalSpace.denseSeq (Code d)
  have hv := TopologicalSpace.denseRange_denseSeq (Code d)
  obtain ⟨b,S,hb,hS,hs,hg,hproj⟩ := exists_periodic_gaussian_law d v
  have hop : (standardCoordinateLaw.map S).IsOpenPosMeasure :=
    ⟨fun U hU hne => (full_support_of_dense_synthesis v hv b hb S hS hs U hU hne).ne'⟩
  exact ⟨standardCoordinateLaw.map S,
    centered_of_fullSupport _ hg hop (fun L => ⟨_,hproj L⟩)⟩

/-- Concrete existence supply on the actual divergence-free Schwartz
kernel, using only the earlier native series and support theorems.
No viscosity-dependent variance changes enter the result. -/
theorem GGH_FIXED_NATIVE_SCHWARTZ_GAUSSIAN (d : ℕ) :
    letI := borel (solenoidalSchwartz d)
    ∃ μ : Measure (solenoidalSchwartz d), CenteredFullSupportGaussian μ := by
  letI := borel (solenoidalSchwartz d)
  letI : BorelSpace (solenoidalSchwartz d) := ⟨rfl⟩
  letI : SecondCountableTopology (solenoidalSchwartz d) := by
    let V := EuclideanSpace ℝ (Fin d)
    letI : SecondCountableTopology 𝓢(V,V) := schwartz_secondCountable
    exact Topology.IsInducing.subtypeVal.secondCountableTopology
  let v := TopologicalSpace.denseSeq (solenoidalSchwartz d)
  have hv := TopologicalSpace.denseRange_denseSeq (solenoidalSchwartz d)
  obtain ⟨b,S,hb,hS,hs,hg,hproj⟩ := exists_solenoidal_gaussian_law v
  have hop : (standardCoordinateLaw.map S).IsOpenPosMeasure :=
    ⟨fun U hU hne => (full_support_of_dense_synthesis v hv b hb S hS hs U hU hne).ne'⟩
  exact ⟨standardCoordinateLaw.map S,
    centered_of_fullSupport _ hg hop (fun L => ⟨_,hproj L⟩)⟩

#check @GGH_FIXED_NATIVE_PERIODIC_GAUSSIAN
#check @GGH_FIXED_NATIVE_SCHWARTZ_GAUSSIAN

end
end Measureman.O5
