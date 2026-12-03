import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import QFASafeH1Restart.RelativeEnergyTests

/-! Finite spatial tests with absolutely continuous time coefficients, in a specified spatial norm. -/
namespace AttackOnStokes.QFAEquivalence3

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

private theorem simple_primitive_tests {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (value : X → E) (g : SimpleFunc ℝ E)
    (hg : ∀ t, g t ∈ range value) :
    ∃ (n : ℕ) (f : Fin n → X) (η : Fin n → ℝ → ℝ),
      (∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) ∧
      (∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, g s) = ∑ i, η i t • value (f i)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), g t = ∑ i, deriv (η i) t • value (f i) := by
  classical
  let I := {e // e ∈ g.range}
  let idx := (Fintype.equivFin I).symm
  have inside (i : I) : i.val ∈ range value := by
    obtain ⟨t, ht⟩ := SimpleFunc.mem_range.mp i.property
    exact ht ▸ hg t
  let f (i : I) := (inside i).choose
  have hf (i : I) : value (f i) = i.val := (inside i).choose_spec
  let χ (i : I) : ℝ → ℝ := (g ⁻¹' {i.val}).indicator (fun _ => 1)
  have interval (i : I) (t : ℝ) : IntervalIntegrable (χ i) volume 0 t := by
    constructor <;> exact (integrableOn_const (by simp [Real.volume_Ioc]) (C := (1:ℝ))).indicator
      (g.measurableSet_fiber _)
  let c (i : I) (t : ℝ) := ∫ s in (0:ℝ)..t, χ i s
  have aeDer (i : I) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv (c i) t = χ i t := by
    filter_upwards [ae_restrict_of_ae (interval i T).ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with t hd ht
    exact (hd (uIcc_of_le hT ▸ Ioc_subset_Icc_self ht) 0 left_mem_uIcc).deriv
  have expand (t : ℝ) : (∑ i : I, χ i t • value (f i)) = g t := by
    let j : I := ⟨g t,g.mem_range_self t⟩
    rw [Finset.sum_eq_single j]
    · simp [χ,j,hf]
    · intro i _ hne
      have ne : g t ≠ i.val := fun h => hne (Subtype.ext h.symm)
      simp [χ,ne]
    · simp
  refine ⟨_,f ∘ idx,fun i => c (idx i),fun i =>
    (interval (idx i) T).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc, ?_, ?_⟩
  · intro t _
    rw [← funext expand, intervalIntegral.integral_finsetSum (fun i _ =>
      ⟨(interval i t).1.smul_const _, (interval i t).2.smul_const _⟩)]
    simp_rw [intervalIntegral.integral_smul_const]
    exact (idx.sum_comp (fun i => c i t • value (f i))).symm
  · filter_upwards [ae_all_iff.mpr aeDer] with t hd
    rw [← expand t]
    simpa only [Function.comp_apply, hd] using
      (idx.sum_comp (fun i => χ i t • value (f i))).symm

/-- After spatial regularization, a square-integrable velocity derivative
taking values in the closure of a test core can be integrated using finite
sums of those tests. The same absolutely continuous coefficients give both
uniform control of the primitive and L² control of its derivative. -/
theorem exists_finite_time_tests {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {T : ℝ} (hT : 0 ≤ T) (value : X → E) (hz : 0 ∈ range value)
    {d : E} (hd : d ∈ closure (range value)) (q : Lp E 2 (volume.restrict (Ioc 0 T)))
    (hq : ∀ᵐ t ∂volume.restrict (Ioc 0 T), q t ∈ closure (range value))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (f : Fin n → X) (η : Fin n → ℝ → ℝ),
      (∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) ∧
      (∀ t ∈ Icc 0 T, ‖(∑ i, η i t • value (f i)) - (d + ∫ s in (0:ℝ)..t, q s)‖ < ε) ∧
      eLpNorm (fun t => (∑ i, deriv (η i) t • value (f i)) - q t) 2
        (volume.restrict (Ioc 0 T)) < ENNReal.ofReal ε := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have qm := (Lp.stronglyMeasurable q).measurable
  let g (n : ℕ) := SimpleFunc.approxOn (fun t => q t) qm (range value) 0 hz n
  have mem (n : ℕ) (t : ℝ) : g n t ∈ range value := SimpleFunc.approxOn_mem qm hz n t
  have lim (p : ℝ≥0∞) (hp : p ≤ 2) :
      Tendsto (fun n => eLpNorm ((g n : ℝ → E) - (q : ℝ → E)) p μ) atTop (𝓝 0) := by
    apply SimpleFunc.tendsto_approxOn_Lp_eLpNorm qm hz (hp.trans_lt (by simp)).ne hq
    simpa only [sub_zero] using ((Lp.memLp q).mono_exponent hp).2
  obtain ⟨k, one, two⟩ := (((lim 1 (by norm_num)).eventually_lt_const
    (ENNReal.ofReal_pos.mpr (half_pos hε))).and
    ((lim 2 le_rfl).eventually_lt_const (ENNReal.ofReal_pos.mpr hε))).exists
  obtain ⟨n,f,η,ac,primitive,ds⟩ := simple_primitive_tests hT value (g k) (mem k)
  obtain ⟨y, ⟨j,rfl⟩, small⟩ := Metric.mem_closure_iff.mp hd (ε/2) (half_pos hε)
  let f' : Fin (n+1) → X := Fin.cases j f
  let η' : Fin (n+1) → ℝ → ℝ := Fin.cases (fun _ => 1) η
  refine ⟨n+1,f',η',Fin.cases (by simp [η', AbsolutelyContinuousOnInterval]; exact tendsto_const_nhds) ac, ?_, ?_⟩
  · intro t ht
    rw [Fin.sum_univ_succ]
    simp only [η',f',Fin.cases_zero,Fin.cases_succ,one_smul,← primitive t ht]
    have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
    have qint : IntegrableOn (fun s => q s) (Ioc 0 T) := (Lp.memLp q).integrable (by norm_num)
    have gi : IntegrableOn (g k) (Ioc 0 T)  := by
      have hi : MemLp (g k) 2 μ := SimpleFunc.memLp_approxOn qm (Lp.memLp q) hz
        ⟨aestronglyMeasurable_const, by simp⟩ k
      exact hi.integrable (by norm_num)
    have ei : IntegrableOn (fun s => g k s - q s) (Ioc 0 T) := gi.sub qint
    have bound : (∫ s in Ioc 0 T, ‖g k s - q s‖) < ε/2 := by
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ ∫ s in Ioc 0 T, ‖g k s - q s‖)).mp
        (by rwa [MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm ei, ← eLpNorm_one_eq_lintegral_enorm])
    have hprefix : ‖(∫ s in (0:ℝ)..t, g k s) - ∫ s in (0:ℝ)..t, q s‖ < ε/2 := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← integral_sub (gi.mono_set sub) (qint.mono_set sub)]
      exact (norm_integral_le_integral_norm _).trans_lt
        ((setIntegral_mono_set ei.norm (.of_forall fun _ => norm_nonneg _) sub.eventuallyLE).trans_lt bound)
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by
      have sm : ‖value j - d‖ < ε/2 := by simpa only [dist_eq_norm, norm_sub_rev] using small
      linarith only [sm,hprefix])
  · apply (le_of_eq (eLpNorm_congr_ae (μ := μ) ?_)).trans_lt two
    filter_upwards [ds] with s h
    simp only [Fin.sum_univ_succ,η',f',Fin.cases_zero,Fin.cases_succ,deriv_const,zero_smul,zero_add]
    rw [← h]
    rfl

end AttackOnStokes.QFAEquivalence3
