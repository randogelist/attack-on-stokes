import BUGEAUD_DURAND.PrimeGrid
import Frontdoor.FrostmanMeasureEdge

/-! Prime-only transport of the existing verified Frostman donor.
The selected hit law is restricted to prime denominators; no quantitative
prime occupancy premise is asserted here.


Quantitative Frostman receiver for the actual restricted ternary measure.
Combines the positive good-tail restriction and finite ternary grid.
Source-only prelean; final support-measurability and rational removal
are assembled separately. -/

namespace BugeaudDurand.PrimeFrostman

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open BugeaudDurand.Cover BugeaudDurand.PrimeHitSeed
open BugeaudDurand.PrimeGoodTail BugeaudDurand.PrimeGrid
open BugeaudDurand.WeightedFlow

open BugeaudDurand.PrimeHitSandwich

noncomputable section

theorem BD_radius_step (n : ℕ) :
    cylinderRadius n = 3 * cylinderRadius (n+1) := by
  unfold cylinderRadius
  rw [pow_succ]
  field_simp

theorem BD_radius_tends_zero : Tendsto cylinderRadius atTop (𝓝 0) := by
  have h := (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (3:ℝ)⁻¹)
    (by norm_num : (3:ℝ)⁻¹ < 1)).tendsto_atTop_zero
  change Tendsto (fun n : ℕ => ((3:ℝ)^n)⁻¹) atTop (𝓝 0)
  simpa only [inv_pow] using h

theorem BD_threshold_radius (s : ℝ) (n : ℕ) :
    threshold s n = cylinderRadius n ^ s := by
  unfold threshold weight cylinderRadius
  rw [Nat.sub_zero, Real.inv_rpow (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
  congr 2
  ring

theorem BD_threshold_tends_zero (s : ℝ) (hs : 0 < s) :
    Tendsto (threshold s) atTop (𝓝 0) := by
  have hr : (0 : ℝ) ≤ (3 : ℝ)^(-s) := Real.rpow_nonneg (by norm_num) _
  have hr' : (3 : ℝ)^(-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have he (n : ℕ) : threshold s n = ((3 : ℝ)^(-s))^n := by
    unfold threshold
    rw [BugeaudDurand.Contraction.BD_weight_zero_pow, ← inv_pow, ← Real.rpow_neg (by norm_num)]
  rw [show threshold s = (fun n : ℕ => ((3:ℝ)^(-s))^n) from funext he]
  exact (summable_geometric_of_lt_one hr hr').tendsto_atTop_zero

/-- Atomlessness follows from the uniform fine-cylinder bound. -/
theorem BD_restricted_real_singleton_zero (S : HitSchedule) (s : ℝ) (hs : 0 < s)
    (N : ℕ) (x : ℝ) : restrictedRealLaw S s N {x} = 0 := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2*threshold s n))
      atTop (𝓝 (0 : ENNReal)) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((BD_threshold_tends_zero s hs).const_mul 2)
  have hbound : ∀ᶠ n : ℕ in atTop,
      restrictedRealLaw S s N {x} ≤ ENNReal.ofReal (2*threshold s n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa [sub_self,zero_mul,zero_add,Set.Icc_self] using
      BD_restricted_real_interval_grid S s hn x x le_rfl
  exact le_antisymm (ge_of_tendsto hlim hbound) zero_le

/-- Adjacent ternary stages give the Frostman interval estimate. -/
theorem BD_restricted_interval_power (S : HitSchedule) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (N : ℕ) (x y : ℝ)
    (hxy : 0 < y-x) (hsmall : y-x < cylinderRadius N) :
    restrictedRealLaw S s N (Set.Icc x y) ≤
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
  exact (BD_restricted_real_interval_grid S s hn x y (by linarith)).trans
    (ENNReal.ofReal_le_ofReal hmul)

/-- Convert the interval estimate into the exact small-set hypothesis
of the native Hausdorff comparison theorem. -/
theorem BD_restricted_frostman (S : HitSchedule) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (N : ℕ) (A : Set ℝ)
    (hA : Metric.ediam A ≤ ENNReal.ofReal (cylinderRadius N/4)) :
    restrictedRealLaw S s N A ≤ ENNReal.ofReal 18 * Metric.ediam A ^ s := by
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
    exact (measure_mono hsub).trans
      ((le_of_eq (BD_restricted_real_singleton_zero S s hs N x)).trans zero_le)
  have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
  have hsub : A ⊆ Set.Icc (x-d) (x+d) := by
    intro y hy
    have hdist : dist y x ≤ d := Metric.dist_le_diam_of_mem' hfinite hy hx
    have habs : |y-x| ≤ d := by simpa only [Real.dist_eq] using hdist
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hinterval := BD_restricted_interval_power S s hs hs1 N (x-d) (x+d)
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
    _ ≤ restrictedRealLaw S s N (Set.Icc (x-d) (x+d)) := measure_mono hsub
    _ ≤ ENNReal.ofReal (9*(2*d)^s) := hinterval
    _ ≤ ENNReal.ofReal (18*d^s) := ENNReal.ofReal_le_ofReal hpow
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤18),
        ← ENNReal.ofReal_rpow_of_nonneg hd0 hs.le, hdreal]

/-- The good-tail measure need not already be normalized: any positive
mass on a set suffices for positive Hausdorff measure by scaling.
This is the positive-mass variant of the precompiled FRONTDOOR receiver. -/
theorem BD_hausdorff_positive_from_mass (S : HitSchedule) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (N : ℕ) (A : Set ℝ)
    (hMass : 0 < restrictedRealLaw S s N A) :
    0 < Measure.hausdorffMeasure s A := by
  let ν := restrictedRealLaw S s N
  let μ : Measure ℝ := ENNReal.ofReal ((18:ℝ)⁻¹) • ν
  have hcmp : μ ≤ Measure.hausdorffMeasure s := by
    apply Measure.le_hausdorffMeasure s μ
      (ENNReal.ofReal (cylinderRadius N/4)) (ENNReal.ofReal_pos.mpr (div_pos (BD_cylinderRadius_pos N) (by norm_num)))
    intro B hB
    calc
      μ B = ENNReal.ofReal ((18:ℝ)⁻¹)*ν B := by simp [μ,Measure.smul_apply,smul_eq_mul]
      _ ≤ ENNReal.ofReal ((18:ℝ)⁻¹)*(ENNReal.ofReal 18*Metric.ediam B^s) :=
        mul_le_mul_of_nonneg_left (BD_restricted_frostman S s hs hs1 N B hB) zero_le
      _ = Metric.ediam B^s := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (18:ℝ)⁻¹)]
        norm_num
  have hp : 0 < μ A := by
    rw [show μ A = ENNReal.ofReal ((18:ℝ)⁻¹)*ν A by simp [μ,Measure.smul_apply,smul_eq_mul]]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) (ne_of_gt hMass)
  exact hp.trans_le (Measure.le_iff'.1 hcmp A)

#print axioms BD_restricted_real_singleton_zero
#print axioms BD_restricted_interval_power
#print axioms BD_restricted_frostman
#print axioms BD_hausdorff_positive_from_mass

end
end BugeaudDurand.PrimeFrostman
