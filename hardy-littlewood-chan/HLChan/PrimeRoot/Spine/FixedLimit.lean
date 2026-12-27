import HLChan.PrimeRoot.Spine.ScoreTransfer

/-!
The fixed center forces an ordinary Hardy–Littlewood ratio for every
fixed member of the admissible family. Only the half exponent is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def FixedRatio (k : ℕ) : Prop :=
  ∀ B : ℕ, ∀ D ∈ family k B,
    Tendsto (fun t : ℕ => (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) /
      expectedHits D (t ^ 2)) atTop (𝓝 1)

/-- A single summand at any fixed width. No division by a reference is
cancelled, so no additional hypothesis on the singular series is needed. -/
theorem fixed_ratio_gap {k B t : ℕ} {D : Finset ℕ} (ht : 1 ≤ t) (hD : D ∈ family k B)
    {C : ℝ} (hmass : familyMass k B (idealScore t) ((t : ℝ) ^ 2) ≤
      C * sparseBudget k t B (1 / 2)) :
    (t : ℝ) * ((primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) / expectedHits D (t ^ 2) - 1) ^ 2 ≤
      C * (B : ℝ) ^ k := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hs : (idealScore t D - (t : ℝ) ^ 2) ^ 2 ≤
      familyMass k B (idealScore t) ((t : ℝ) ^ 2) :=
    Finset.single_le_sum (f := fun E => (idealScore t E - (t : ℝ) ^ 2) ^ 2)
      (fun _ _ => sq_nonneg _) hD
  have h := hs.trans hmass
  unfold sparseBudget idealScore at h
  rw [Real.rpow_add (pow_pos ht' 2), Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq ht'.le, mul_div_assoc] at h
  apply (mul_le_mul_iff_right₀ (pow_pos ht' 3)).mp
  convert h using 1 <;> ring

theorem fixedRatio_of_fixed {k : ℕ} (h : FixedAt k 4) : FixedRatio k := by
  intro B D hD
  let U := max 1 B
  have hu : 1 ≤ U := le_max_left _ _
  have hd : D ∈ family k U := family_mono k (le_max_right 1 B) hD
  obtain ⟨C, _, hc⟩ := h (1 / 2) (by norm_num)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (C * (U : ℝ) ^ k / ε ^ 2)
  filter_upwards [hc, eventually_ge_atTop U, eventually_ge_atTop N] with t hm ht htn
  have ht1 := hu.trans ht
  have ht2 : t ≤ t ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ ht1
  have hgap := fixed_ratio_gap ht1 hd (hm U hu (by omega))
  have hlt : C * (U : ℝ) ^ k < (t : ℝ) * ε ^ 2 :=
    (div_lt_iff₀ (pow_pos he 2)).mp (hN.trans_le (by exact_mod_cast htn))
  rw [Real.dist_eq]
  by_contra! hbad
  have hs := pow_le_pow_left₀ he.le hbad 2
  rw [sq_abs] at hs
  exact (not_le_of_gt hlt) ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg t)).trans hgap)

/-- For decreasing densities, extending a prefix by a given proportion
increases its total by at most that proportion. -/
private theorem density_prefix_compare {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d)
    {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) {a : ℝ} (ha : (y : ℝ) ≤ a * (x : ℝ)) :
    densitySum D x ≤ densitySum D y ∧ densitySum D y ≤ a * densitySum D x := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x from hx)
  have he := densitySum_add D x (y - x)
  rw [Nat.add_sub_of_le hxy] at he
  have hd : ∀ d ∈ Composite194.shift x D, 1 ≤ d := by
    intro d hd
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd
    omega
  have hlo : (x : ℝ) * countDensity D x ≤ densitySum D x := by
    calc
      _ = ∑ _n ∈ Finset.Icc 1 x, countDensity D x := by
        rw [Finset.sum_const, nsmul_eq_mul, show (Finset.Icc 1 x).card = x by simp [Nat.card_Icc]]
      _ ≤ _ := Finset.sum_le_sum fun n hn =>
        countDensity_antitone hD (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  have hhi : densitySum (Composite194.shift x D) (y - x) ≤
      ((y - x : ℕ) : ℝ) * countDensity D x := by
    unfold densitySum
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 (y - x), countDensity D x := by
        refine Finset.sum_le_sum ?_
        intro n _
        rw [countDensity_shift]
        exact countDensity_antitone hD hx (by omega)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  rw [he]
  refine ⟨le_add_of_nonneg_right (densitySum_bounds hd _).1, ?_⟩
  apply (mul_le_mul_iff_right₀ hx').mp
  have h1 := mul_le_mul_of_nonneg_left hhi hx'.le
  have h2 := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) (y - x))
  rw [Nat.cast_sub hxy] at h1 h2
  linarith only [h1, h2, mul_le_mul_of_nonneg_right ha (densitySum_bounds hD x).1]

private theorem ratio_prefix_compare {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d)
    {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) {a : ℝ} (ha : (y : ℝ) ≤ a * (x : ℝ))
    (hR : 0 < expectedHits D x) :
    0 < expectedHits D y ∧ (primeTupleCount ⟨D⟩ x : ℝ) / expectedHits D x ≤
      (primeTupleCount ⟨D⟩ y : ℝ) / expectedHits D y * a := by
  have hS : 0 ≤ (ShiftPattern.mk D).singularSeries := by
    by_contra! hbad
    exact (not_le_of_gt hR) (mul_nonpos_of_nonpos_of_nonneg hbad.le (densitySum_bounds hD x).1)
  obtain ⟨hl, hu⟩ := density_prefix_compare hD hx hxy ha
  have hy : 0 < expectedHits D y := hR.trans_le (mul_le_mul_of_nonneg_left hl hS)
  have hb : expectedHits D y ≤ a * expectedHits D x := by
    unfold expectedHits
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left hu hS
  have hp := primeTupleCount_add D x (y - x)
  rw [Nat.add_sub_of_le hxy] at hp
  have hp' : (primeTupleCount ⟨D⟩ x : ℝ) ≤ (primeTupleCount ⟨D⟩ y : ℝ) := by
    rw [hp]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨hy, ?_⟩
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hR hy, mul_assoc]
  exact mul_le_mul hp' hb hy.le (Nat.cast_nonneg _)

def FixedRatioAll (k : ℕ) : Prop :=
  ∀ B : ℕ, ∀ D ∈ family k B,
    Tendsto (fun x : ℕ => (primeTupleCount ⟨D⟩ x : ℝ) / expectedHits D x) atTop (𝓝 1)

/-- Squeeze any length between consecutive squares. Positivity on large
squares follows from the limiting ratio and nonnegative ordinary counts. -/
theorem fixedRatioAll_of_fixedRatio {k : ℕ} (h : FixedRatio k) : FixedRatioAll k := by
  intro B D hD
  have hs : ∀ d ∈ D, 1 ≤ d := by
    have hu := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).1
    exact fun _ hd => (Finset.mem_Icc.mp (hu hd)).1
  let r (x : ℕ) := (primeTupleCount ⟨D⟩ x : ℝ) / expectedHits D x
  let a (t : ℕ) := (1 + 1 / (t : ℝ)) ^ 2
  have hr : Tendsto (fun t : ℕ => r (t ^ 2)) atTop (𝓝 1) := h B D hD
  have ha : Tendsto a atTop (𝓝 1) := by
    have h1 : Tendsto (fun _t : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [a, add_zero, one_pow] using
      (h1.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).pow 2
  have ht : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop (N ^ 2)] with x hx
    exact Nat.le_sqrt'.mpr hx
  have hlo : Tendsto (fun t : ℕ => r (t ^ 2) / a t) atTop (𝓝 1) := by
    have hdiv := hr.div ha (by norm_num)
    rw [div_one] at hdiv
    refine hdiv.congr' (Eventually.of_forall ?_)
    intro t
    rfl
  have hhi : Tendsto (fun t : ℕ => r ((t + 1) ^ 2) * a t) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_mul] using (hr.comp (tendsto_add_atTop_nat 1)).mul ha
  have hg : ∀ᶠ x : ℕ in atTop, r ((Nat.sqrt x) ^ 2) / a (Nat.sqrt x) ≤ r x ∧
      r x ≤ r ((Nat.sqrt x + 1) ^ 2) * a (Nat.sqrt x) := by
    filter_upwards [ht.eventually_ge_atTop 1,
      ht.eventually (hr.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with x hx hp
    let t := Nat.sqrt x
    have ht1 : 1 ≤ t := hx
    have hl : t ^ 2 ≤ x := Nat.le_sqrt'.mp le_rfl
    have hu : x ≤ (t + 1) ^ 2 := (Nat.lt_succ_sqrt' x).le
    have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht1)
    have hpa : 0 < a t := by unfold a; positivity
    have he : (((t + 1) ^ 2 : ℕ) : ℝ) = a t * ((t ^ 2 : ℕ) : ℝ) := by
      unfold a
      push_cast
      field_simp
      <;> ring
    have hR : 0 < expectedHits D (t ^ 2) := by
      by_contra! hb
      have hh : 0 < r (t ^ 2) := hp
      exact (not_le_of_gt hh) (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hb)
    have hl' : ((t ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hl
    have hu' : (x : ℝ) ≤ (((t + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hu
    have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
    obtain ⟨hxR, hlow⟩ := ratio_prefix_compare hs ht2 hl (hu'.trans_eq he) hR
    refine ⟨(div_le_iff₀ hpa).mpr hlow, ?_⟩
    exact (ratio_prefix_compare hs (ht2.trans hl) hu
      (he.le.trans (mul_le_mul_of_nonneg_left hl' hpa.le)) hxR).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp ht) (hhi.comp ht)
    (hg.mono fun _ hx => hx.1) (hg.mono fun _ hx => hx.2)

theorem fixedRatioAll_of_fixed {k : ℕ} (h : FixedAt k 4) : FixedRatioAll k :=
  fixedRatioAll_of_fixedRatio (fixedRatio_of_fixed h)

end MasterPackage.HardyLittlewood.PrimeRoot
