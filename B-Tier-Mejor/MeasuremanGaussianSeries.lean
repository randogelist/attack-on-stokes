import MeasuremanEuclideanData
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Basic

open Filter MeasureTheory ProbabilityTheory
open scoped SchwartzMap Topology ENNReal NNReal

namespace Measureman

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Absolute summability in the Schwartz seminorms gives a Schwartz function
whose values are the pointwise sums, with explicit bounds on every seminorm. -/
private theorem exists_schwartz_sum (f : ℕ → 𝓢(E,F))
    (hf : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (f j)) :
    ∃ S : 𝓢(E,F), (∀ x, S x = ∑' j, f j x) ∧
      ∀ k n, SchwartzMap.seminorm ℝ k n S ≤ ∑' j, SchwartzMap.seminorm ℝ k n (f j) := by
  let v (n j : ℕ) := SchwartzMap.seminorm ℝ 0 n (f j)
  have hv (n : ℕ) (_ : (n : ℕ∞) ≤ ⊤) : Summable (v n) := hf 0 n
  have hd (n j : ℕ) (x : E) (_ : (n : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ n (f j) x‖ ≤ v n j := (f j).norm_iteratedFDeriv_le_seminorm ℝ n x
  have hs (j : ℕ) := (f j).smooth ⊤
  have hb (k n : ℕ) (x : E) :
      ‖x‖^k * ‖iteratedFDeriv ℝ n (fun y => ∑' j, f j y) x‖ ≤
        ∑' j, SchwartzMap.seminorm ℝ k n (f j) := by
    let D (j : ℕ) := iteratedFDeriv ℝ n (f j) x
    have hD : Summable fun j => ‖D j‖ := Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => hd n j x le_top) (hf 0 n)
    rw [iteratedFDeriv_tsum_apply hs hv hd le_top]
    change ‖x‖^k * ‖∑' j, D j‖ ≤ _
    calc
      _ ≤ ‖x‖^k * ∑' j, ‖D j‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hD) (by positivity)
      _ = ∑' j, ‖x‖^k * ‖D j‖ := (tsum_mul_left).symm
      _ ≤ _ := (hD.mul_left _).tsum_le_tsum (fun j => (f j).le_seminorm ℝ k n x) (hf k n)
  let S : 𝓢(E,F) := ⟨fun y => ∑' j, f j y, contDiff_tsum hs hv hd,
    fun k n => ⟨_, hb k n⟩⟩
  exact ⟨S, fun _ => rfl, fun k n => S.seminorm_le_bound ℝ k n
    (tsum_nonneg fun _ => apply_nonneg _ _) (hb k n)⟩

/-- The convergence is in the full Schwartz topology. -/
theorem exists_schwartz_partial_sum_limit (f : ℕ → 𝓢(E,F))
    (hf : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (f j)) :
    ∃ S : 𝓢(E,F), Tendsto (fun m => ∑ j ∈ Finset.range m, f j) atTop (𝓝 S) := by
  obtain ⟨S, hS, _⟩ := exists_schwartz_sum f hf
  refine ⟨S, ((schwartz_withSeminorms ℝ E F).tendsto_nhds _ _).mpr ?_⟩
  rintro ⟨k,n⟩ ε hε
  have ht := tendsto_sum_nat_add (fun j => SchwartzMap.seminorm ℝ k n (f j))
  filter_upwards [ht.eventually_lt_const hε] with m hm
  obtain ⟨T, hT, hb⟩ := exists_schwartz_sum (fun j => f (j+m))
    (fun a b => (summable_nat_add_iff m).mpr (hf a b))
  have he : (∑ j ∈ Finset.range m, f j) + T = S := by
    ext x
    rw [add_apply, sum_apply, hS, hT]
    exact (Summable.of_norm_bounded (hf 0 0) (fun j => (f j).norm_le_seminorm ℝ x)).sum_add_tsum_nat_add m
  rw [← he, sub_add_cancel_left]
  simpa only [SchwartzMap.schwartzSeminormFamily_apply, map_neg_eq_map] using (hb k n).trans_lt hm

/-- The countable product used for the fixed reference coordinates. -/
noncomputable def standardCoordinateLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

instance : IsProbabilityMeasure standardCoordinateLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private noncomputable def coordinateSize (ω : ℕ → ℝ) (j : ℕ) : ℝ≥0 :=
  (1/2 : ℝ≥0)^j * ‖ω j‖₊

/-- Coordinate sequences with geometrically weighted summable absolute values. -/
def summableCoordinates : Set (ℕ → ℝ) :=
  {ω | Summable (coordinateSize ω)}

private theorem measurable_coordinateSize (j : ℕ) :
    Measurable (fun ω : ℕ → ℝ => (coordinateSize ω j : ℝ≥0∞)) := by
  unfold coordinateSize
  fun_prop

private theorem measurableSet_summableCoordinates : MeasurableSet summableCoordinates := by
  have he : summableCoordinates = {ω | ∑' j, (coordinateSize ω j : ℝ≥0∞) ≠ ∞} := by
    ext ω
    exact ENNReal.tsum_coe_ne_top_iff_summable.symm
  rw [he]
  exact (measurableSet_eq_fun (Measurable.tsum measurable_coordinateSize) measurable_const).compl

theorem ae_summableCoordinates : ∀ᵐ ω ∂standardCoordinateLaw, ω ∈ summableCoordinates := by
  let G := gaussianReal 0 1
  let M := ∫⁻ x : ℝ, ‖x‖ₑ ∂G
  have hM : M ≠ ∞ := by
    have h : Integrable id G := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    exact h.hasFiniteIntegral.ne
  have hI (j : ℕ) : ∫⁻ ω, (coordinateSize ω j : ℝ≥0∞) ∂standardCoordinateLaw =
      ((↑((1/2 : ℝ≥0)^j) : ℝ≥0∞)) * M := by
    simp only [coordinateSize, ENNReal.coe_mul, ← enorm_eq_nnnorm]
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => G) j).lintegral_comp (by fun_prop : Measurable (fun x : ℝ => ‖x‖ₑ))
  have hg : Summable (fun j : ℕ => (1/2 : ℝ≥0)^j) :=
    NNReal.summable_geometric (by norm_num)
  have hsum : ∫⁻ ω, ∑' j, (coordinateSize ω j : ℝ≥0∞) ∂standardCoordinateLaw ≠ ∞ := by
    rw [lintegral_tsum (fun j => (measurable_coordinateSize j).aemeasurable)]
    simp_rw [hI]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr hg) hM
  filter_upwards [ae_lt_top (Measurable.tsum measurable_coordinateSize) hsum] with ω hω
  exact ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne

omit [CompleteSpace F] in
/-- Fixed strictly positive weights work simultaneously for every Schwartz
seminorm and every coordinate sequence in one measurable full-measure set. -/
private theorem exists_schwartz_weights (v : ℕ → 𝓢(E,F)) :
    ∃ b : ℕ → ℝ, (∀ j, 0 < b j) ∧ ∀ ω ∈ summableCoordinates, ∀ k n,
      Summable fun j => SchwartzMap.seminorm ℝ k n ((b j * ω j) • v j) := by
  let P (j : ℕ) := ∑ k ∈ Finset.range (j+1), ∑ n ∈ Finset.range (j+1), SchwartzMap.seminorm ℝ k n (v j)
  have hP (j : ℕ) : 0 ≤ P j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  let b (j : ℕ) := (1/2 : ℝ)^j / (1 + P j)
  have hb (j : ℕ) : 0 < b j := div_pos (by positivity) (by linarith [hP j])
  refine ⟨b, hb, fun ω hω k n => ?_⟩
  have hs : Summable (fun j => (coordinateSize ω j : ℝ)) := NNReal.summable_coe.mpr hω
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (max k n)] with j hj
  have hk : k ∈ Finset.range (j+1) := Finset.mem_range.mpr (by omega)
  have hn : n ∈ Finset.range (j+1) := Finset.mem_range.mpr (by omega)
  have hkn : SchwartzMap.seminorm ℝ k n (v j) ≤ P j :=
    (Finset.single_le_sum (fun _ _ => apply_nonneg _ _) hn).trans
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) hk)
  have hbd : b j * SchwartzMap.seminorm ℝ k n (v j) ≤ (1/2 : ℝ)^j := by
    calc
      _ ≤ b j * (1 + P j) := mul_le_mul_of_nonneg_left (by linarith) (hb j).le
      _ = _ := div_mul_cancel₀ _ (by linarith [hP j] : 1+P j ≠ 0)
  rw [Real.norm_of_nonneg (apply_nonneg _ _), map_smul_eq_mul, norm_mul, Real.norm_of_nonneg (hb j).le]
  change b j * ‖ω j‖ * _ ≤ ↑((1 / 2 : ℝ≥0)^j * ‖ω j‖₊)
  push_cast
  calc
    _ = (b j * SchwartzMap.seminorm ℝ k n (v j)) * ‖ω j‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbd (norm_nonneg _)

instance solenoidalSchwartz_pseudoMetrizable (d : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (solenoidalSchwartz d) := by
  let V := EuclideanSpace ℝ (Fin d)
  let _ : (uniformity 𝓢(V,V)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : TopologicalSpace.PseudoMetrizableSpace 𝓢(V,V) := UniformSpace.pseudoMetrizableSpace
  exact Topology.IsInducing.subtypeVal.pseudoMetrizableSpace

/-- For any prescribed real divergence-free directions, one fixed weighting
synthesizes an actual measurable datum under independent standard normals.
The series converges almost surely in the solenoidal Schwartz topology. -/
theorem exists_solenoidal_gaussian_series {d : ℕ} (v : ℕ → solenoidalSchwartz d) :
    letI := borel (solenoidalSchwartz d)
    ∃ (b : ℕ → ℝ) (S : (ℕ → ℝ) → solenoidalSchwartz d), (∀ j, 0 < b j) ∧ Measurable S ∧
      ∀ ω ∈ summableCoordinates,
        Tendsto (fun m => ∑ j ∈ Finset.range m, (b j * ω j) • v j) atTop (𝓝 (S ω)) := by
  let _ := borel (solenoidalSchwartz d)
  let _ : BorelSpace (solenoidalSchwartz d) := ⟨rfl⟩
  obtain ⟨b, hb, hbounds⟩ := exists_schwartz_weights (fun j => (v j).val)
  let partialSum (m : ℕ) (ω : ℕ → ℝ) : solenoidalSchwartz d :=
    ∑ j ∈ Finset.range m, (b j * ω j) • v j
  have hex (ω : ℕ → ℝ) (hω : ω ∈ summableCoordinates) :
      ∃ s : solenoidalSchwartz d, Tendsto (fun m => partialSum m ω) atTop (𝓝 s) := by
    obtain ⟨s, hs⟩ := exists_schwartz_partial_sum_limit _ (hbounds ω hω)
    have hlim : Tendsto (fun m => (partialSum m ω).val) atTop (𝓝 s) := by
      simpa only [partialSum, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hs
    have hmem : s ∈ solenoidalSchwartz d := (isClosed_solenoidalSchwartz d).mem_of_tendsto hlim
      (Eventually.of_forall fun m => (partialSum m ω).property)
    exact ⟨⟨s,hmem⟩, tendsto_subtype_rng.mpr hlim⟩
  classical
  let S (ω : ℕ → ℝ) : solenoidalSchwartz d := if hω : ω ∈ summableCoordinates then
    (hex ω hω).choose else 0
  have hlim (ω) (hω : ω ∈ summableCoordinates) :
      Tendsto (fun m => partialSum m ω) atTop (𝓝 (S ω)) := by
    simpa [S, hω] using (hex ω hω).choose_spec
  refine ⟨b, S, hb, ?_, hlim⟩
  let T (m : ℕ) := summableCoordinates.indicator (partialSum m)
  have hc (m : ℕ) : Continuous (partialSum m) := by
    dsimp [partialSum]
    fun_prop
  apply measurable_of_tendsto_metrizable (f := T) (fun m => (hc m).measurable.indicator measurableSet_summableCoordinates)
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases hω : ω ∈ summableCoordinates
  · simpa [T, hω] using hlim ω hω
  · simp [T, S, hω]

private theorem summableCoordinates_of_abs_le_one {ω : ℕ → ℝ} (h : ∀ j, |ω j| ≤ 1) :
    ω ∈ summableCoordinates := by
  apply NNReal.summable_coe.mp
  apply Summable.of_nonneg_of_le (fun _ => NNReal.coe_nonneg _)
    (f := fun j : ℕ => (1/2 : ℝ)^j) _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  intro j
  simp only [coordinateSize, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (h j)

private theorem summable_projection_sq {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] (v : ℕ → X) (b : ℕ → ℝ) (S : (ℕ → ℝ) → X)
    (hs : ∀ ω ∈ summableCoordinates, Tendsto (fun m => ∑ j ∈ Finset.range m,
      (b j * ω j) • v j) atTop (𝓝 (S ω))) (L : X →L[ℝ] ℝ) :
    Summable fun j => (b j * L (v j))^2 := by
  let c (j : ℕ) := b j * L (v j)
  let sign (j : ℕ) : ℝ := if 0 ≤ c j then 1 else -1
  have hdom : sign ∈ summableCoordinates := summableCoordinates_of_abs_le_one fun j => by
    dsimp [sign]; split <;> norm_num
  have he (j) : (b j * sign j) * L (v j) = |c j| := by
    rw [mul_right_comm, ← show c j = b j * L (v j) from rfl]
    dsimp [sign]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have ht := L.continuous.continuousAt.tendsto.comp (hs sign hdom)
  have ht' : Tendsto (fun m => ∑ j ∈ Finset.range m, |c j|) atTop (𝓝 (L (S sign))) := by
    simpa only [Function.comp_def, map_sum, map_smul, smul_eq_mul, he] using ht
  have ha : Summable (fun j => |c j|) :=
    (summable_iff_not_tendsto_nat_atTop_of_nonneg (fun _ => abs_nonneg _)).mpr (by
      intro hinf
      obtain ⟨j,hlo,hhi⟩ := ((tendsto_atTop.1 hinf (L (S sign)+1)).and
        (ht'.eventually_lt_const (lt_add_one _))).exists
      exact (not_lt_of_ge hlo) hhi)
  have hsmall := ha.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  apply Summable.of_norm_bounded_eventually ha
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hsmall] with j hj
  change ‖c j ^ 2‖ ≤ |c j|
  rw [norm_pow, Real.norm_eq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) hj.le

/-- Almost sure convergence of the scalar projections identifies their
laws as centered Gaussians with the sum of the coordinate variances. -/
private theorem scalar_series_law (c : ℕ → ℝ) (Z : (ℕ → ℝ) → ℝ) (hZ : Measurable Z)
    (hc : Summable fun j => (c j)^2)
    (hs : ∀ᵐ ω ∂standardCoordinateLaw, Tendsto (fun m => ∑ j ∈ Finset.range m, c j * ω j)
      atTop (𝓝 (Z ω))) :
    standardCoordinateLaw.map Z = gaussianReal 0 (∑' j, (c j)^2).toNNReal := by
  let X (j : ℕ) (ω : ℕ → ℝ) := c j * ω j
  let Y (m : ℕ) (ω : ℕ → ℝ) := ∑ j ∈ Finset.range m, X j ω
  have hX (j) : Measurable (X j) := by dsimp [X]; fun_prop
  have hind : iIndepFun X standardCoordinateLaw := iIndepFun_infinitePi
    (X := fun j x => c j * x) (fun _ => by fun_prop)
  have heval (j : ℕ) : standardCoordinateLaw.map (fun ω => ω j) = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi _ j).map_eq
  have hchar (j : ℕ) (t : ℝ) : charFun (standardCoordinateLaw.map (X j)) t =
      Complex.exp (-((c j : ℂ)^2) * (t : ℂ)^2 / 2) := by
    rw [show X j = (fun ω => c j * ω j) from rfl, charFun_map_mul_comp (measurable_pi_apply j).aemeasurable, heval,
      charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have hfinite (m : ℕ) (t : ℝ) : charFun (standardCoordinateLaw.map (Y m)) t =
      Complex.exp (-(↑(∑ j ∈ Finset.range m, (c j)^2) : ℂ) * (t : ℂ)^2 / 2) := by
    have hh := (hind.restrict (Finset.range m)).charFun_map_fun_finsetSum_eq_prod
      (fun j _ => (hX j).aemeasurable)
    change charFun (standardCoordinateLaw.map (fun ω => ∑ j ∈ Finset.range m, X j ω)) t = _
    rw [hh, Finset.prod_apply]
    simp_rw [hchar]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have hY (m) : Measurable (Y m) := Finset.measurable_fun_sum _ fun j _ => hX j
  have hdist := tendstoInDistribution_of_ae_tendsto
    (fun m => (hY m).aemeasurable) hZ.aemeasurable hs
  apply Measure.ext_of_charFun
  funext t
  have ht := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hdist.tendsto t
  change Tendsto (fun m => charFun (standardCoordinateLaw.map (Y m)) t) atTop
    (𝓝 (charFun (standardCoordinateLaw.map Z) t)) at ht
  simp_rw [hfinite] at ht
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ (tsum_nonneg fun _ => sq_nonneg _)]
  apply tendsto_nhds_unique ht
  have hcont : Continuous (fun x : ℝ => Complex.exp (-(x : ℂ) * (t : ℂ)^2 / 2)) := by fun_prop
  simpa only [neg_mul, neg_div, Function.comp_def] using hcont.continuousAt.tendsto.comp hc.hasSum.tendsto_sum_nat

/-- A convergent synthesis map gives a centered Gaussian on the data space.
Its variance in a continuous linear observable is the sum of the squared
weighted coordinates of that observable. -/
theorem gaussian_synthesis_law {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup X] [Module ℝ X] (v : ℕ → X) (b : ℕ → ℝ) (S : (ℕ → ℝ) → X) (hS : Measurable S)
    (hs : ∀ ω ∈ summableCoordinates, Tendsto (fun m => ∑ j ∈ Finset.range m,
      (b j * ω j) • v j) atTop (𝓝 (S ω))) :
    IsGaussian (standardCoordinateLaw.map S) ∧ ∀ L : X →L[ℝ] ℝ,
      (standardCoordinateLaw.map S).map L = gaussianReal 0 (∑' j, (b j * L (v j))^2).toNNReal := by
  suffices H : ∀ L : X →L[ℝ] ℝ,
      (standardCoordinateLaw.map S).map L = gaussianReal 0 (∑' j, (b j * L (v j))^2).toNNReal from
    ⟨isGaussian_of_map_eq_gaussianReal (fun L => ⟨0, _, H L⟩), H⟩
  intro L
  rw [Measure.map_map L.continuous.measurable hS]
  apply scalar_series_law _ _ (L.continuous.measurable.comp hS) (summable_projection_sq v b S hs L)
  filter_upwards [ae_summableCoordinates] with ω hω
  have ht := L.continuous.continuousAt.tendsto.comp (hs ω hω)
  simpa only [Function.comp_def, map_sum, map_smul, smul_eq_mul, mul_right_comm (b _) (ω _)] using ht

/-- On the real divergence-free Schwartz space this constructs the reference
law and its measurable coordinate realization for any prescribed directions. -/
theorem exists_solenoidal_gaussian_law {d : ℕ} (v : ℕ → solenoidalSchwartz d) :
    letI := borel (solenoidalSchwartz d)
    ∃ (b : ℕ → ℝ) (S : (ℕ → ℝ) → solenoidalSchwartz d), (∀ j, 0 < b j) ∧ Measurable S ∧
      (∀ ω ∈ summableCoordinates, Tendsto (fun m => ∑ j ∈ Finset.range m,
        (b j * ω j) • v j) atTop (𝓝 (S ω))) ∧ IsGaussian (standardCoordinateLaw.map S) ∧
      ∀ L : solenoidalSchwartz d →L[ℝ] ℝ, (standardCoordinateLaw.map S).map L =
        gaussianReal 0 (∑' j, (b j * L (v j))^2).toNNReal := by
  let _ := borel (solenoidalSchwartz d)
  let _ : BorelSpace (solenoidalSchwartz d) := ⟨rfl⟩
  obtain ⟨b, S, hb, hm, hs⟩ := exists_solenoidal_gaussian_series v
  exact ⟨b, S, hb, hm, hs, gaussian_synthesis_law v b S hm hs⟩

/-- Bounded diagonal maps preserve the domain of convergence. -/
theorem summableCoordinates_mul {r ω : ℕ → ℝ} {M : ℝ} (hr : ∀ j, |r j| ≤ M)
    (hω : ω ∈ summableCoordinates) : (fun j => r j * ω j) ∈ summableCoordinates := by
  apply NNReal.summable_coe.mp
  have hh := (NNReal.summable_coe.mpr hω).mul_left M
  refine Summable.of_nonneg_of_le (fun _ => NNReal.coe_nonneg _) (fun j => ?_) hh
  simp only [coordinateSize, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, abs_mul]
  calc
    _ = |r j| * (↑((1 / 2 : ℝ≥0)^j) * |ω j|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hr j) (by positivity)

/-- Bounded reweighting, in particular a finite positive change of standard
deviations, has the stated centered Gaussian distribution. Each linear
observable seeing a retained, nonzero direction has positive variance. -/
theorem gaussian_rescaled_synthesis_law {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup X] [Module ℝ X] (v : ℕ → X) (b : ℕ → ℝ) (S : (ℕ → ℝ) → X) (hS : Measurable S)
    (hs : ∀ ω ∈ summableCoordinates, Tendsto (fun m => ∑ j ∈ Finset.range m,
      (b j * ω j) • v j) atTop (𝓝 (S ω))) (r : ℕ → ℝ) {M : ℝ} (hr : ∀ j, |r j| ≤ M) :
    let μ := standardCoordinateLaw.map (fun ω => S (fun j => r j * ω j))
    IsGaussian μ ∧ ∀ L : X →L[ℝ] ℝ,
      ∃ V : ℝ≥0, μ.map L = gaussianReal 0 V ∧
        (∀ j, b j * r j * L (v j) ≠ 0 → 0 < V) := by
  let T (ω : ℕ → ℝ) := S (fun j => r j * ω j)
  let a (j : ℕ) := b j * r j
  have hm : Measurable T := hS.comp (measurable_pi_lambda _ fun j => measurable_const.mul (measurable_pi_apply j))
  have ht (ω) (hω : ω ∈ summableCoordinates) :
      Tendsto (fun m => ∑ j ∈ Finset.range m, (a j * ω j) • v j) atTop (𝓝 (T ω)) := by
    simpa only [a, T, mul_assoc] using hs _ (summableCoordinates_mul hr hω)
  obtain ⟨hg, hproj⟩ := gaussian_synthesis_law v a T hm ht
  refine ⟨hg, fun L => ⟨_, hproj L, fun j hj => ?_⟩⟩
  apply Real.toNNReal_pos.mpr
  have hh := summable_projection_sq v a T ht L
  have hpos : 0 < (a j * L (v j))^2 := sq_pos_of_ne_zero hj
  exact hpos.trans_le (hh.le_tsum j (fun _ _ => sq_nonneg _))

end Measureman

#print axioms Measureman.exists_solenoidal_gaussian_law
#print axioms Measureman.gaussian_rescaled_synthesis_law
