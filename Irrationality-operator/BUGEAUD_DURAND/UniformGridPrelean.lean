import BUGEAUD_DURAND.FrostmanPrelean

/-! Generalize the actual ternary grid receiver to any measure.
Instantiated by both the hit-flow law and the masked fair-digit law.
Source-only PreLean. -/
namespace BugeaudDurand.UniformGrid

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open BugeaudDurand.Cover BugeaudDurand.Grid BugeaudDurand.GoodTail
open BugeaudDurand.Frostman

noncomputable section

def UniformGrid (ν : Measure ℝ) (s : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∀ x y : ℝ, x ≤ y →
    ν (Set.Icc x y) ≤ ENNReal.ofReal (((y-x)*(3 : ℝ)^n+2)*threshold s n)

/-- Atomlessness follows from the uniform fine-cylinder bound. -/
theorem BD_uniform_grid_singleton_zero (ν : Measure ℝ) (s : ℝ) (hs : 0 < s)
    (N : ℕ) (hg : UniformGrid ν s N) (x : ℝ) : ν {x} = 0 := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2*threshold s n))
      atTop (𝓝 (0 : ENNReal)) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((BD_threshold_tends_zero s hs).const_mul 2)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ν {x} ≤ ENNReal.ofReal (2*threshold s n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa [sub_self,zero_mul,zero_add,Set.Icc_self] using
      hg n hn x x le_rfl
  exact le_antisymm (ge_of_tendsto hlim hbound) zero_le

/-- Adjacent ternary stages give the Frostman interval estimate. -/
theorem BD_uniform_grid_interval_power (ν : Measure ℝ) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (N : ℕ) (hg : UniformGrid ν s N) (x y : ℝ)
    (hxy : 0 < y-x) (hsmall : y-x < cylinderRadius N) :
    ν (Set.Icc x y) ≤
      ENNReal.ofReal (9*(y-x)^s) := by
  obtain ⟨n,hn,hnext,hprev⟩ :=
    NumberTheory.Frontdoor.adjacent_scale_index BD_radius_tends_zero N
      (y-x) hxy hsmall
  have hM : (0 : ℝ) < (3 : ℝ)^n := by positivity
  have hgrid : (y-x)*(3 : ℝ)^n+2 ≤ 3 := by
    have hh := mul_le_mul_of_nonneg_right hprev.le hM.le
    have he := BD_radius_mul_denominator n
    nlinarith only [hh,he]
  have hrbound : cylinderRadius n ≤ 3*(y-x) := by
    rw [BD_radius_step]
    exact mul_le_mul_of_nonneg_left hnext (by norm_num)
  have hrpow := Real.rpow_le_rpow (BD_cylinderRadius_pos n).le hrbound hs.le
  have h3 : (3 : ℝ)^s ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hs1
  have hmul :
      ((y-x)*(3:ℝ)^n+2)*threshold s n ≤ 9*(y-x)^s := by
    rw [BD_threshold_radius]
    calc
      _ ≤ 3*cylinderRadius n^s :=
        mul_le_mul_of_nonneg_right hgrid (Real.rpow_nonneg (BD_cylinderRadius_pos n).le _)
      _ ≤ 3*(3*(y-x))^s := mul_le_mul_of_nonneg_left hrpow (by norm_num)
      _ = 3*((3:ℝ)^s*(y-x)^s) := by rw [Real.mul_rpow (by norm_num) hxy.le]
      _ ≤ 3*(3*(y-x)^s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hxy.le _))
          (by norm_num)
      _ = _ := by ring
  exact (hg n hn x y (by linarith)).trans
    (ENNReal.ofReal_le_ofReal hmul)

/-- Convert the interval estimate into the exact small-set hypothesis
of the native Hausdorff comparison theorem. -/
theorem BD_uniform_grid_frostman (ν : Measure ℝ) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (N : ℕ) (hg : UniformGrid ν s N) (A : Set ℝ)
    (hA : Metric.ediam A ≤ ENNReal.ofReal (cylinderRadius N/4)) :
    ν A ≤ ENNReal.ofReal 18 * Metric.ediam A ^ s := by
  have hD := BD_cylinderRadius_pos N
  have hfinite : Metric.ediam A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  let d := Metric.diam A
  have hd0 : 0 ≤ d := Metric.diam_nonneg
  have hdsmall : d ≤ cylinderRadius N/4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA
  have hdreal : ENNReal.ofReal d = Metric.ediam A := ENNReal.ofReal_toReal hfinite
  by_cases hEmpty : A = ∅
  · subst A
    simp
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
  by_cases hd : d = 0
  · have hsub : A ⊆ {x} := by
      intro y hy
      have hh : dist y x ≤ d := Metric.dist_le_diam_of_mem' hfinite hy hx
      have hzero : dist y x = 0 := le_antisymm (by simpa [hd] using hh) dist_nonneg
      exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp hzero)
    calc
      ν A ≤ ν {x} := measure_mono hsub
      _ = 0 := BD_uniform_grid_singleton_zero ν s hs N hg x
      _ ≤ _ := zero_le
  have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
  have hsub : A ⊆ Set.Icc (x-d) (x+d) := by
    intro y hy
    have hdist : dist y x ≤ d := Metric.dist_le_diam_of_mem' hfinite hy hx
    have habs : |y-x| ≤ d := by simpa only [Real.dist_eq] using hdist
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hinterval := BD_uniform_grid_interval_power ν s hs hs1 N hg (x-d) (x+d)
    (by linarith) (by linarith)
  have hlen : (x+d)-(x-d) = 2*d := by ring
  rw [hlen] at hinterval
  have h2 : (2 : ℝ)^s ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hs1
  have hpow : 9*(2*d)^s ≤ 18*d^s := by
    rw [Real.mul_rpow (by norm_num) hd0]
    calc
      _ ≤ 9*(2*d^s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd0 _))
          (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ν (Set.Icc (x-d) (x+d)) := measure_mono hsub
    _ ≤ ENNReal.ofReal (9*(2*d)^s) := hinterval
    _ ≤ ENNReal.ofReal (18*d^s) := ENNReal.ofReal_le_ofReal hpow
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤18),
        ← ENNReal.ofReal_rpow_of_nonneg hd0 hs.le, hdreal]

/-- The good-tail measure need not already be normalized: any positive
mass on a set suffices for positive Hausdorff measure by scaling.
This is the positive-mass variant of the precompiled FRONTDOOR receiver. -/
theorem BD_uniform_grid_hausdorff_positive (ν : Measure ℝ) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (N : ℕ) (hg : UniformGrid ν s N) (A : Set ℝ)
    (hMass : 0 < ν A) :
    0 < Measure.hausdorffMeasure s A := by
  let μ : Measure ℝ := ENNReal.ofReal ((18:ℝ)⁻¹) • ν
  have hcmp : μ ≤ Measure.hausdorffMeasure s := by
    apply Measure.le_hausdorffMeasure s μ
      (ENNReal.ofReal (cylinderRadius N/4)) (ENNReal.ofReal_pos.mpr (div_pos (BD_cylinderRadius_pos N) (by norm_num)))
    intro B hB
    calc
      μ B = ENNReal.ofReal ((18:ℝ)⁻¹)*ν B := by simp [μ,Measure.smul_apply,smul_eq_mul]
      _ ≤ ENNReal.ofReal ((18:ℝ)⁻¹)*(ENNReal.ofReal 18*Metric.ediam B^s) :=
        mul_le_mul_of_nonneg_left (BD_uniform_grid_frostman ν s hs hs1 N hg B hB) zero_le
      _ = Metric.ediam B^s := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (18:ℝ)⁻¹)]
        norm_num
  have hp : 0 < μ A := by
    rw [show μ A = ENNReal.ofReal ((18:ℝ)⁻¹)*ν A by simp [μ,Measure.smul_apply,smul_eq_mul]]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) (ne_of_gt hMass)
  exact hp.trans_le (Measure.le_iff'.1 hcmp A)

#print axioms BD_uniform_grid_singleton_zero
#print axioms BD_uniform_grid_frostman
#print axioms BD_uniform_grid_hausdorff_positive

end
end BugeaudDurand.UniformGrid
