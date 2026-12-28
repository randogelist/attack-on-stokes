import MMSMPhysical.TotalAction.Transport.Spine.Weak
import MMSMPhysical.TotalAction.Compact.Spine.Spectral
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel

/-!
BX43. Algebra of the skew potential and density in the inherited L² norm.
Both branches use finite radial energy measures. The whole-space cutoff
is applied in an ambient normed space, since multiplication by a scalar
cutoff need not preserve the solenoidal constraint.
-/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

section Symbol

variable {ι : Type*}

/-- Equation (104), on the retained frequencies. -/
def skewPotential (κ : ι → ℝ) (z : ι → ℂ) (ω : ℝ) (i j : ι) : ℂ :=
  -Complex.I * (((κ j : ℂ) * z i - (κ i : ℂ) * z j) / (ω : ℂ) ^ 2)

theorem skewPotential_swap (κ : ι → ℝ) (z : ι → ℂ) (ω : ℝ) (i j : ι) :
    skewPotential κ z ω i j = -skewPotential κ z ω j i := by
  unfold skewPotential
  ring

/-- The multiplier preserves the Fourier conjugation symmetry of real fields. -/
theorem skewPotential_conj (κ : ι → ℝ) (z : ι → ℂ) (ω : ℝ) (i j : ι) :
    skewPotential (fun a => -κ a) (fun a => conj (z a)) ω i j =
      conj (skewPotential κ z ω i j) := by
  simp only [skewPotential, Complex.ofReal_neg, map_mul, map_div₀, map_sub,
    map_pow, Complex.conj_neg_I, Complex.conj_ofReal]
  ring

private theorem skew_unit (a b : ℂ) : Complex.I * a * (-Complex.I * b) = a * b := by
  calc
    _ = -(Complex.I ^ 2) * (a * b) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

variable [Fintype ι] {κ : ι → ℝ} {z : ι → ℂ} {ω : ℝ}

/-- The row divergence recovers each component of the transverse vector. -/
theorem skewPotential_row (hs : ∑ j, κ j ^ 2 = ω ^ 2) (hw : 0 < ω)
    (hz : ∑ j, (κ j : ℂ) * z j = 0) (i : ι) :
    ∑ j, Complex.I * (κ j : ℂ) * skewPotential κ z ω i j = z i := by
  have hs' : ∑ j, (κ j : ℂ) ^ 2 = (ω : ℂ) ^ 2 := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using congrArg Complex.ofReal hs
  have hw' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  calc
    _ = ((∑ j, (κ j : ℂ) ^ 2) * z i -
        (κ i : ℂ) * (∑ j, (κ j : ℂ) * z j)) / (ω : ℂ) ^ 2 := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [skewPotential, skew_unit]
      ring
    _ = z i := by
      rw [hs', hz, mul_zero, sub_zero]
      exact (div_eq_iff (pow_ne_zero _ hw')).mpr (mul_comm _ _)

private theorem skew_entry (κ : ι → ℝ) (z : ι → ℂ) (hw : 0 < ω) (i j : ι) :
    (‖skewPotential κ z ω i j‖ * ω ^ 2) ^ 2 ≤
      2 * (κ j ^ 2 * ‖z i‖ ^ 2) + 2 * (κ i ^ 2 * ‖z j‖ ^ 2) := by
  rw [skewPotential, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_mul_cancel₀ _ (pow_ne_zero _ hw.ne')]
  have hs (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith only [sq_nonneg (a - b)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ((hs _ _).trans_eq ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Pointwise Frobenius estimate before applying Plancherel. -/
theorem skewPotential_frobenius (hs : ∑ j, κ j ^ 2 = ω ^ 2) (hw : 0 < ω) (z : ι → ℂ) :
    (∑ i, ∑ j, ‖skewPotential κ z ω i j‖ ^ 2) * ω ^ 2 ≤ 4 * (∑ i, ‖z i‖ ^ 2) := by
  have hrow (i : ι) :
      (∑ j, ‖skewPotential κ z ω i j‖ ^ 2) * (ω ^ 2) ^ 2 ≤
        2 * (ω ^ 2 * ‖z i‖ ^ 2) + 2 * (κ i ^ 2 * (∑ j, ‖z j‖ ^ 2)) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j, (2 * (κ j ^ 2 * ‖z i‖ ^ 2) + 2 * (κ i ^ 2 * ‖z j‖ ^ 2)) := by
        refine Finset.sum_le_sum ?_
        intro j _
        simpa only [mul_pow] using skew_entry κ z hw i j
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs,
          ← Finset.mul_sum, ← Finset.mul_sum]
  refine le_of_mul_le_mul_right ?_ (pow_pos hw 2)
  rw [mul_assoc, ← sq (ω ^ 2), Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => hrow i)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, hs]
  ring

/-- The frequency gap yields the square of the multiplier bound 2n. -/
theorem skewPotential_bound (hs : ∑ j, κ j ^ 2 = ω ^ 2) {n : ℝ} (hn : 0 < n)
    (hω : 1 / n ≤ ω) (z : ι → ℂ) :
    (∑ i, ∑ j, ‖skewPotential κ z ω i j‖ ^ 2) ≤ (2 * n) ^ 2 * (∑ i, ‖z i‖ ^ 2) := by
  have hw : 0 < ω := (one_div_pos.mpr hn).trans_le hω
  have h1 := (div_le_iff₀ hn).mp hω
  have h2 := pow_le_pow_left₀ zero_le_one h1 2
  rw [one_pow, mul_pow] at h2
  let m := ∑ i, ∑ j, ‖skewPotential κ z ω i j‖ ^ 2
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    m ≤ m * (ω ^ 2 * n ^ 2) := le_mul_of_one_le_right hm h2
    _ = m * ω ^ 2 * n ^ 2 := (mul_assoc _ _ _).symm
    _ ≤ 4 * (∑ i, ‖z i‖ ^ 2) * n ^ 2 :=
      mul_le_mul_of_nonneg_right (skewPotential_frobenius hs hw z) (sq_nonneg _)
    _ = _ := by ring

/-- Squared Frobenius norm of the tensor with the low ball removed. -/
def skewEnergy (n : ℝ) (κ : ι → ℝ) (z : ι → ℂ) (ω : ℝ) : ℝ :=
  if 1 / n < ω then ∑ i, ∑ j, ‖skewPotential κ z ω i j‖ ^ 2 else 0

/-- The integrated potential bound from the Fourier energy of the
original vector. The radius is angular on either frequency space. -/
theorem skewPotential_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n E : ℝ} (hn : 0 < n) (hE : 0 ≤ E)
    (k : X → ι → ℝ) (a : X → ι → ℂ) (r : X → ℝ)
    (hs : ∀ᵐ x ∂μ, ∑ j, k x j ^ 2 = r x ^ 2)
    (hi : Integrable (fun x => ∑ i, ‖a x i‖ ^ 2) μ)
    (he : (∫ x, ∑ i, ‖a x i‖ ^ 2 ∂μ) ≤ E ^ 2)
    (hm : AEStronglyMeasurable (fun x => skewEnergy n (k x) (a x) (r x)) μ) :
    Integrable (fun x => skewEnergy n (k x) (a x) (r x)) μ ∧
      Real.sqrt (∫ x, skewEnergy n (k x) (a x) (r x) ∂μ) ≤ 2 * n * E := by
  let F := fun x => skewEnergy n (k x) (a x) (r x)
  let G := fun x => (2 * n) ^ 2 * (∑ i, ‖a x i‖ ^ 2)
  have hg : Integrable G μ := hi.const_mul _
  have hfg : ∀ᵐ x ∂μ, F x ≤ G x := by
    filter_upwards [hs] with x hx
    unfold F skewEnergy
    split_ifs with h
    · exact skewPotential_bound hx hn h.le (a x)
    · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf : Integrable F μ := by
    refine hg.mono' hm ?_
    filter_upwards [hfg] with x hx
    have h0 : 0 ≤ F x := by
      unfold F skewEnergy
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    rwa [Real.norm_of_nonneg h0]
  refine ⟨hf, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  refine (integral_mono_ae hf hg hfg).trans ?_
  unfold G
  rw [integral_const_mul, mul_pow (2 * n)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- Commuting mixed partials of a skew tensor leave a skew array of
second derivatives. Its total sum, the double divergence, vanishes. -/
theorem skew_double_sum (a : ι → ι → ℝ) (h : ∀ i j, a i j = -a j i) :
    ∑ i, ∑ j, a i j = 0 := by
  have he : ∑ i, ∑ j, a i j = -(∑ i, ∑ j, a i j) := by
    calc
      _ = ∑ i, ∑ j, -a j i := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  linarith only [he]

end Symbol

/-- The measure is the pushforward of squared energy under the spatial
or Fourier radius, depending on the term being estimated. -/
def radialMass (μ : Measure ℝ) (s : Set ℝ) : ℝ :=
  ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ

/-- A common dominated-convergence lemma for all three tails in §31. -/
theorem radialMass_vanish (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ → Set ℝ)
    (hm : ∀ n, MeasurableSet (s n))
    (hout : ∀ᵐ r ∂μ, ∀ᶠ n in atTop, r ∉ s n) :
    Tendsto (fun n => Real.sqrt (radialMass μ (s n))) atTop (𝓝 0) := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  let F := fun n => (s n).indicator (fun _ => (1 : ℝ))
  have h : Tendsto (fun n => ∫ r, F n r ∂μ) atTop (𝓝 (∫ _r, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ h1 ?_
    · exact Eventually.of_forall fun n => (h1.indicator (hm n)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun r => ?_
      by_cases hr : r ∈ s n
      · simp only [F, indicator_of_mem hr, norm_one, le_refl]
      · simp only [F, indicator_of_notMem hr, norm_zero, zero_le_one]
    · filter_upwards [hout] with r hr
      apply tendsto_const_nhds.congr'
      filter_upwards [hr] with n hn
      exact (indicator_of_notMem hn (fun _ => (1 : ℝ))).symm
  simpa only [integral_zero, Real.sqrt_zero, radialMass, F] using h.sqrt

private theorem abs_measurable_real : Measurable (fun x : ℝ => |x|) := by
  simpa only [Real.norm_eq_abs] using (continuous_norm : Continuous (fun x : ℝ => ‖x‖)).measurable

theorem radialMass_exterior (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℝ => Real.sqrt (radialMass μ {r | n < |r|})) atTop (𝓝 0) := by
  apply radialMass_vanish μ (fun n => {r | n < |r|})
    (fun _ => measurableSet_lt measurable_const abs_measurable_real)
  exact Eventually.of_forall fun r => (eventually_ge_atTop |r|).mono fun _ hn => not_lt.mpr hn

theorem radialMass_far (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℝ => Real.sqrt (radialMass μ (Ioi (n ^ 2)))) atTop (𝓝 0) := by
  apply radialMass_vanish μ (fun n => Ioi (n ^ 2)) (fun _ => measurableSet_Ioi)
  refine Eventually.of_forall fun r => ?_
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop (1 : ℝ)] with n hn hn1
  exact not_lt.mpr (show r ≤ n ^ 2 by nlinarith only [hn, hn1])

/-- The strict high mask discards the closed low ball. Only the atom at
zero matters in the limit, including for a measure with other atoms. -/
theorem radialMass_near (σ : Measure ℝ) [IsFiniteMeasure σ] (hp : ∀ᵐ ω ∂σ, 0 < |ω|) :
    Tendsto (fun n : ℝ => Real.sqrt (radialMass σ {r | |r| ≤ 1 / n})) atTop (𝓝 0) := by
  apply radialMass_vanish σ (fun n => {r | |r| ≤ 1 / n})
    (fun _ => measurableSet_le abs_measurable_real measurable_const)
  have ht : Tendsto (fun n : ℝ => 1 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hp] with ω hw
  filter_upwards [ht.eventually (Iio_mem_nhds hw)] with n hn
  exact not_le.mpr hn

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One spatial cutoff. Here g is the field after low-frequency removal,
χ is the ambient contraction at physical radius n², w is the cutoff
derivative term, and p is the tensor L² norm. -/
def WholeCut (j : H →ₗᵢ[ℝ] V) (σ μ : Measure ℝ) (c n : ℝ) (f φ : H) : Prop :=
  ∃ (g : H) (χ : V →L[ℝ] V) (w : V) (p : ℝ),
    j φ = χ (j g) + w ∧
    (∀ v, ‖χ v‖ ≤ ‖v‖) ∧
    ‖g - f‖ ^ 2 ≤ radialMass σ {r | |r| ≤ 1 / n} ∧
    ‖j f - χ (j f)‖ ^ 2 ≤ radialMass μ (Ioi (n ^ 2)) ∧
    p ≤ 2 * n * ‖f‖ ∧ ‖w‖ ≤ (c / n ^ 2) * p

private theorem norm_le_root {E : Type*} [NormedAddCommGroup E] {x : E} {r : ℝ}
    (h : ‖x‖ ^ 2 ≤ r) : ‖x‖ ≤ Real.sqrt r := by
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _)] at h'

/-- Equation (105). Only φ and g need membership in the solenoidal space. -/
theorem WholeCut.error {j : H →ₗᵢ[ℝ] V} {σ μ : Measure ℝ} {c n : ℝ} {f φ : H}
    (h : WholeCut j σ μ c n f φ) (hc : 0 ≤ c) (hn : 1 ≤ n) :
    ‖φ - f‖ ≤ Real.sqrt (radialMass σ {r | |r| ≤ 1 / n}) +
      Real.sqrt (radialMass μ (Ioi (n ^ 2))) + (2 * c * ‖f‖) / n := by
  obtain ⟨g,χ,w,p,hφ,hχ,hg,hf,hp,hw⟩ := h
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hw' : ‖w‖ ≤ (2 * c * ‖f‖) / n := by
    refine hw.trans ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ c / n ^ 2)).trans_eq ?_)
    field_simp <;> ring
  have hsplit : j (φ - f) = χ (j (g - f)) - (j f - χ (j f)) + w := by
    rw [map_sub, map_sub, map_sub, hφ]
    abel
  have hlow := (hχ (j (g - f))).trans ((j.norm_map _).le.trans (norm_le_root hg))
  rw [← j.norm_map (φ - f), hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ hw')
  exact (norm_sub_le _ _).trans (add_le_add hlow (norm_le_root hf))

/-- The two alternatives supply single-scale test realizations. No density,
continuity in the cutoff scale or convergence premise occurs here. -/
inductive TestCore (S : Set H) : Prop where
  | torus (cuts : ∀ f : H, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ n : ℝ, 1 ≤ n → ∃ φ ∈ S, ‖φ - f‖ ^ 2 ≤ radialMass μ {r | n < |r|}) : TestCore S
  | whole {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (j : H →ₗᵢ[ℝ] W)
      (c : ℝ) (hc : 0 ≤ c)
      (cuts : ∀ f : H, ∃ σ μ : Measure ℝ, IsFiniteMeasure σ ∧ IsFiniteMeasure μ ∧
        (∀ᵐ ω ∂σ, 0 < |ω|) ∧ ∀ n : ℝ, 1 ≤ n → ∃ φ ∈ S, WholeCut j σ μ c n f φ) :
      TestCore S

/-- In the periodic branch the only test-space condition is membership
of each finite low-frequency truncation. -/
theorem TestCore.of_torus {S : Set H} (d : Calculus H)
    (h : ∀ f : H, ∀ n : ℝ, 1 ≤ n → f - d.high n f ∈ S) : TestCore S := by
  refine TestCore.torus (fun f => ⟨d.μ f, d.finite f, ?_⟩)
  intro n hn
  refine ⟨f - d.high n f, h f n hn, ?_⟩
  rw [show f - d.high n f - f = -d.high n f by abel, norm_neg]
  exact (d.high_mass n f).le

/-- The deleted Fourier energy for the same multiplier as in Cutoff. -/
theorem Calculus.deleted (d : Calculus H) (f : H) (b : ℝ) :
    ‖d.high b f - f‖ ^ 2 = radialMass (d.μ f) {r | |r| ≤ b} := by
  have ho : ⟪d.high b f, d.high b f⟫ = ⟪d.high b f, f⟫ := by
    simpa only [Calculus.Q, frequency, pow_zero, one_mul] using d.orth b 0 f f
  have he : ‖f‖ ^ 2 - radialMass (d.μ f) {r | |r| ≤ b} = ‖d.high b f‖ ^ 2 := by
    rw [← d.moment_zero, d.high_mass]
    simpa only [Calculus.lowMoment, pow_zero, radialMass] using d.remainder 0 b f
  rw [norm_sub_sq_real, ← ho, real_inner_self_eq_norm_sq]
  linarith only [he]

/-- In whole space it remains to realize a spatially localized test
from the skew potential of the retained high part. -/
theorem TestCore.of_whole {S : Set H} (d : Calculus H) (j : H →ₗᵢ[ℝ] V)
    (c : ℝ) (hc : 0 ≤ c) (hp : ∀ f, ∀ᵐ ω ∂(d.μ f), 0 < |ω|)
    (cuts : ∀ f : H, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ n : ℝ, 1 ≤ n → ∃ φ ∈ S, ∃ (χ : V →L[ℝ] V) (w : V) (p : ℝ),
        j φ = χ (j (d.high (1 / n) f)) + w ∧
        (∀ v, ‖χ v‖ ≤ ‖v‖) ∧
        ‖j f - χ (j f)‖ ^ 2 ≤ radialMass μ (Ioi (n ^ 2)) ∧
        p ≤ 2 * n * ‖f‖ ∧ ‖w‖ ≤ (c / n ^ 2) * p) : TestCore S := by
  refine TestCore.whole j c hc ?_
  intro f
  obtain ⟨μ,hμ,hcut⟩ := cuts f
  refine ⟨d.μ f,μ,d.finite f,hμ,hp f,?_⟩
  intro n hn
  obtain ⟨φ,hφ,χ,w,p,hid,hop,hf,hs,hw⟩ := hcut n hn
  exact ⟨φ,hφ,d.high (1/n) f,χ,w,p,hid,hop,(d.deleted f (1/n)).le,hf,hs,hw⟩

theorem TestCore.dense {S : Set H} (h : TestCore S) : Dense S := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  cases h with
  | torus cuts =>
    obtain ⟨μ,hμ,hcut⟩ := cuts f
    letI : IsFiniteMeasure μ := hμ
    obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      ((radialMass_exterior μ).eventually (Iio_mem_nhds hε))).exists
    obtain ⟨φ,hφ,he⟩ := hcut n hn
    refine ⟨φ,hφ,?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (norm_le_root he).trans_lt hs
  | whole j c hc cuts =>
    obtain ⟨σ,μ,hσ,hμ,hp,hcut⟩ := cuts f
    letI : IsFiniteMeasure σ := hσ
    letI : IsFiniteMeasure μ := hμ
    have hr : Tendsto (fun n : ℝ => (2 * c * ‖f‖) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hv := ((radialMass_near σ hp).add (radialMass_far μ)).add hr
    rw [add_zero, add_zero] at hv
    obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hv.eventually (Iio_mem_nhds hε))).exists
    obtain ⟨φ,hφ,he⟩ := hcut n hn
    refine ⟨φ,hφ,?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (he.error hc hn).trans_lt hs

end MMSMPhysical.TotalAction.Realize.R05.Compact
end
