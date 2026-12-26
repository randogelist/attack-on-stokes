import Spine.SunEuler
import Spine.WXNonzero
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! Abel smoothing of a finite trace, with a degree-independent L² error.
The energy controls the loss at the boundary and dominates each fixed
interior series. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private noncomputable def sunPotentialGap (p : TrigPoly) (r : ℝ) : TrigPoly :=
  (Finsupp.onFinset p.1.support (fun n => (1-r^n) * p.1 n)
    (fun n hn => Finsupp.mem_support_iff.mpr (fun h => hn (by rw [h, mul_zero]))),
   Finsupp.onFinset p.2.support (fun i => (1-r^(i+1)) * p.2 i)
    (fun i hi => Finsupp.mem_support_iff.mpr (fun h => hi (by rw [h, mul_zero]))))

private theorem sunPotentialGap_cos (p : TrigPoly) (r : ℝ) (n : ℕ) :
    (sunPotentialGap p r).1 n = (1-r^n) * p.1 n := by
  simp only [sunPotentialGap, Finsupp.onFinset_apply]

private theorem sunPotentialGap_sin (p : TrigPoly) (r : ℝ) (n : ℕ) :
    sineCoeff (sunPotentialGap p r) n = (1-r^n) * sineCoeff p n := by
  cases n <;> simp [sunPotentialGap, sineCoeff, Finsupp.onFinset_apply]

private theorem sunPotentialGap_support (p : TrigPoly) (r : ℝ) :
    angularSupport (sunPotentialGap p r) ⊆ angularSupport p := by
  intro n hn
  rcases Finset.mem_union.mp hn with hc | hs
  · apply Finset.mem_union_left
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact (Finsupp.mem_support_iff.mp hc) (by rw [sunPotentialGap_cos, hz, mul_zero])
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem Nat.succ ?_)
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact (Finsupp.mem_support_iff.mp hi) (by
      simp only [sunPotentialGap, Finsupp.onFinset_apply, hz, mul_zero])

private theorem sunPotentialGap_factor {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (1-r^n)^2 ≤ (1-r) * (n : ℝ) := by
  have ha := sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le (n := n))
  have hb : 1-r^n ≤ 1 := sub_le_self _ (pow_nonneg hr.1.le _)
  rw [pow_two]
  refine (mul_le_of_le_one_right ha hb).trans ?_
  clear ha hb
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr hr.2.le)
      (pow_le_one₀ hr.1.le hr.2.le (n := k))
    linarith only [ih, hu]

noncomputable def sunPotentialSmooth (p : TrigPoly) (r x : ℝ) : ℝ :=
  (trigEval p x - p.1 0) -
    (trigEval (sunPotentialGap p r) x - (sunPotentialGap p r).1 0)

theorem sunPotentialSmooth_continuous (p : TrigPoly) (r : ℝ) :
    Continuous (sunPotentialSmooth p r) :=
  ((analyticOnNhd_trigEval p).continuous.sub continuous_const).sub
    ((analyticOnNhd_trigEval (sunPotentialGap p r)).continuous.sub continuous_const)

theorem sunPotentialSmooth_error (p : TrigPoly) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval p x - p.1 0) - sunPotentialSmooth p r x)^2) ≤
      2 * (1-r) * dirichletEnergy p := by
  have ht := wx_trace_bound (sunPotentialGap p r)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at ht
  simp only [sunPotentialSmooth, sub_sub_cancel]
  refine ht.trans ?_
  rw [wx_energy, show 2 * (1-r) *
      (Real.pi * ∑ n ∈ angularSupport p, (n : ℝ) * wxMode p n) =
      2 * Real.pi * ((1-r) * ∑ n ∈ angularSupport p, (n : ℝ) * wxMode p n) by ring]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have hs : (angularSupport (sunPotentialGap p r)).erase 0 ⊆ angularSupport p :=
    Finset.Subset.trans (Finset.erase_subset _ _) (sunPotentialGap_support p r)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => wxMode_nonneg (sunPotentialGap p r) n)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro n _
  have he : wxMode (sunPotentialGap p r) n = (1-r^n)^2 * wxMode p n := by
    simp only [wxMode, sunPotentialGap_cos, sunPotentialGap_sin]
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sunPotentialGap_factor hr n) (wxMode_nonneg p n)

private theorem sunPotential_radial_sum (p : TrigPoly) (x : ℝ) :
    HasSum (fun i : ℕ => radialCoeff p x (i+1)) (trigEval p x - p.1 0) := by
  have hs : HasSum (radialCoeff p x) (trigEval p x) := by
    rw [← polarTrace_one]
    simp only [polarTrace, one_pow, one_mul]
    refine hasSum_sum_of_ne_finset_zero ?_
    intro n hn
    obtain ⟨hc, ht⟩ := wx_coeff_zero p n hn
    simp [radialCoeff, hc, ht]
  have hz : radialCoeff p x 0 = p.1 0 := by simp [radialCoeff]
  simpa only [Finset.sum_range_one, hz] using (hasSum_nat_add_iff' 1).mpr hs

theorem sunPotentialSmooth_sum (p : TrigPoly) (r x : ℝ) :
    HasSum (fun i : ℕ => r^(i+1) * radialCoeff p x (i+1)) (sunPotentialSmooth p r x) := by
  refine ((sunPotential_radial_sum p x).sub
    (sunPotential_radial_sum (sunPotentialGap p r) x)).congr_fun ?_
  intro i
  simp only [radialCoeff, sunPotentialGap_cos, sunPotentialGap_sin]
  ring

theorem sunPotentialSmooth_tendsto {p : ℕ → TrigPoly} {σ r : ℝ} (x : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hp : Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 σ))
    {g : ℕ → ℝ} {L : ℝ}
    (ht : ∀ i : ℕ, Tendsto (fun j => r^(i+1) * radialCoeff (p j) x (i+1))
      atTop (𝓝 (g i)))
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop (𝓝 L)) :
    Tendsto (fun j => sunPotentialSmooth (p j) r x) atTop (𝓝 L) := by
  let M := Real.sqrt ((σ+1) / Real.pi)
  let a (j i : ℕ) := r^(i+1) * radialCoeff (p j) x (i+1)
  have hsum : Summable (fun i : ℕ => r^i * M) :=
    (hasSum_geometric_of_lt_one hr.1.le hr.2).summable.mul_right M
  have hb : ∀ᶠ j in atTop, ∀ i, ‖a j i‖ ≤ r^i * M := by
    filter_upwards [hp.eventually (eventually_lt_nhds (lt_add_one σ))] with j hj
    intro i
    have hu : |radialCoeff (p j) x (i+1)| ≤ M := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      refine (le_add_of_nonneg_right (sq_nonneg (tangentialCoeff (p j) x (i+1)))).trans ?_
      rw [wx_rotate_sq]
      exact (wxMode_le (p j) (Nat.succ_pos i)).trans
        (div_le_div_of_nonneg_right hj.le Real.pi_pos.le)
    unfold a
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _), pow_succ]
    exact mul_le_mul (mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le)
      hu (abs_nonneg _) (pow_nonneg hr.1.le _)
  have hg : Summable g := hsum.of_norm_bounded fun i =>
    le_of_tendsto (ht i).norm (hb.mono fun _ hj => hj i)
  have he : (∑' i, g i) = L := tendsto_nhds_unique hg.hasSum.tendsto_sum_nat hs
  have hu := tendsto_tsum_of_dominated_convergence (f := a) (g := g) hsum ht hb
  rw [he] at hu
  exact hu.congr' (Eventually.of_forall fun j => (sunPotentialSmooth_sum (p j) r x).tsum_eq)

private noncomputable def sunPotentialTest (x : ℝ) (i : ℕ) : TrigPoly :=
  (Finsupp.single (i+1) (Real.cos (((i+1 : ℕ) : ℝ) * x)),
    Finsupp.single i (Real.sin (((i+1 : ℕ) : ℝ) * x)))

private theorem sunPotentialTest_eval (x y : ℝ) (i : ℕ) :
    trigEval (sunPotentialTest x i) y = Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) := by
  rw [mul_sub, Real.cos_sub]
  simp [trigEval, sunPotentialTest]

private theorem sunPotentialTest_energy (p : TrigPoly) (x : ℝ) (i : ℕ) :
    energyPair p (sunPotentialTest x i) =
      Real.pi * (((i+1 : ℕ) : ℝ) * radialCoeff p x (i+1)) := by
  simp [energyPair, sunPotentialTest, radialCoeff, sineCoeff] <;> ring

theorem sunPotential_mode_limit {E : Set ℝ} {m : ℝ} {p : ℕ → TrigPoly}
    {f : ℝ → ℝ} (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (hf : IntegrableOn f E)
    (he : ∀ q : TrigPoly, Tendsto (fun j => energyPair (p j) q) atTop (𝓝 (steklovEig 1 E *
      ((∫ y in E, f y * trigEval q y) - (∫ y in E, f y) * (∫ y in E, trigEval q y) / m))))
    (r x : ℝ) (i : ℕ) :
    Tendsto (fun j => r^(i+1) * radialCoeff (p j) x (i+1)) atTop
      (𝓝 ((steklovEig 1 E / Real.pi) * ∫ y in E, r^(i+1) / ((i+1 : ℕ) : ℝ) *
        Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * (f y - (∫ t in E, f t) / m))) := by
  let q := sunPotentialTest x i
  let c := (∫ t in E, f t) / m
  have hc := (analyticOnNhd_trigEval q).continuous
  have hq : IntegrableOn (trigEval q) E := hc.integrableOn_Icc.mono_set
    (hs.trans Ico_subset_Icc_self)
  have hi : IntegrableOn (fun y => f y * trigEval q y) E :=
    Integrable.mul_bdd (c := 1) hf hc.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, show trigEval q y = _ from sunPotentialTest_eval x y i]
        exact Real.abs_cos_le_one _)
  let a := r^(i+1) / ((i+1 : ℕ) : ℝ)
  have heq (y : ℝ) :
      a * Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * (f y - c) =
      a * (f y * trigEval q y - c * trigEval q y) := by
    unfold q
    rw [sunPotentialTest_eval]
    ring
  change Tendsto _ _ (𝓝 ((steklovEig 1 E / Real.pi) * ∫ y in E,
    a * Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * (f y - c)))
  simp only [heq]
  rw [integral_const_mul, integral_sub hi (hq.const_mul c), integral_const_mul]
  have hl := ((he q).div_const Real.pi).const_mul a
  have heq' : a * (steklovEig 1 E * ((∫ y in E, f y * trigEval q y) -
      (∫ y in E, f y) * (∫ y in E, trigEval q y) / m) / Real.pi) =
      steklovEig 1 E / Real.pi * (a * ((∫ y in E, f y * trigEval q y) -
        c * (∫ y in E, trigEval q y))) := by
    unfold c
    ring
  rw [heq'] at hl
  refine hl.congr' (Eventually.of_forall fun j => ?_)
  unfold a q
  rw [sunPotentialTest_energy]
  have hn : 0 < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  have hπ := Real.pi_pos
  field_simp

#print axioms sunPotentialSmooth_error
#print axioms sunPotentialSmooth_tendsto
#print axioms sunPotential_mode_limit

end SteklovOdd
