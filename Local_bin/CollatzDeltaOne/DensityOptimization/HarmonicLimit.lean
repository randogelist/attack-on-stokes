import CollatzDeltaOne.Positive.Trimmed.main

/-!
Harmonic estimates for Local_bin/CollatzDeltaOne at 2c3f98d389c222d83b460e896d1293f039b49034.
See Density-bound.md, §§1 and 6.

The finite input is a weighted lower bound along cutoffs N = 1,000,000 n.
The upper endpoint can be included because each new hit has nonnegative weight.
The proof of the analytic implication only needs the cumulative counts.
-/

noncomputable section
namespace CollatzDeltaOne.HarmonicLimit
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Inclusive ordinary count. -/
def A (n : ℕ) : ℝ := (DensityCounts.count hit (n + 1) : ℝ)

/-- Odd cumulative count expressed as a difference, since 2k reaches 1 iff k does. -/
def H (n : ℕ) : ℝ := A n - A (n / 2)

private theorem half_ratio :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat (show 0 < (2 : ℕ) by decide))).div_const 2
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : ((n % 2 : ℕ) : ℝ) + 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mod_add_div n 2
  change (1 - ((n % 2 : ℕ) : ℝ) / (n : ℝ)) / 2 = ((n / 2 : ℕ) : ℝ) / (n : ℝ)
  field_simp
  linarith only [he]

theorem odd_limit {δ : ℝ} (h : Tendsto share atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => H n / (n : ℝ)) atTop (𝓝 (δ / 2)) := by
  have ht := h.sub ((h.comp (Nat.tendsto_div_const_atTop (show (2 : ℕ) ≠ 0 by decide))).mul
    half_ratio)
  rw [show δ - δ * (1 / 2) = δ / 2 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 2 by omega)
  change A n / (n : ℝ) - A (n / 2) / ((n / 2 : ℕ) : ℝ) *
    (((n / 2 : ℕ) : ℝ) / (n : ℝ)) = (A n - A (n / 2)) / (n : ℝ)
  field_simp
  <;> ring

def harm (F : ℕ → ℝ) (l u : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioc l u, (F k - F (k - 1)) / (k : ℝ)

def width : ℝ := Real.log (1000000 / 399999 : ℝ)

theorem width_pos : 0 < width := Real.log_pos (by norm_num)

/-- A Taylor lower bound on exp, through degree seven. -/
theorem width_bound : width ≤ 9163 / 10000 := by
  unfold width
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1000000 / 399999)).mpr
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg
    (show (0 : ℝ) ≤ 9163 / 10000 by norm_num) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem log_increment (k : ℕ) (hk : 0 < k) :
    1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx := Real.log_le_sub_one_of_pos (div_pos hk' hs)
  rw [Real.log_div hk'.ne' hs.ne'] at hx
  have he : (k : ℝ) / ((k + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) = 1 := by
    rw [← add_div, Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity : (k : ℝ) + 1 ≠ 0)
  linarith only [he, hx]

/-- Partial summation retaining the endpoint terms, which cancel in the limit. -/
theorem partial_upper (F : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {l u : ℕ} (hl : 0 < l) (hu : l ≤ u)
    (bound : ∀ k ≥ l, F k / (k : ℝ) ≤ c) :
    harm F l u ≤ F u / (u : ℝ) - F l / (l : ℝ) +
      c * (Real.log (u : ℝ) - Real.log (l : ℝ)) := by
  induction u, hu using Nat.le_induction with
  | base => simp [harm]
  | succ k hk ih =>
    have hk' : 0 < k := hl.trans_le hk
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk'
    have hstep : F k / (k : ℝ) * (1 / ((k+1 : ℕ) : ℝ)) ≤
        c * (Real.log ((k+1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
      (mul_le_mul_of_nonneg_right (bound k hk)
        (by positivity : (0 : ℝ) ≤ 1 / ((k+1 : ℕ) : ℝ))).trans
        (mul_le_mul_of_nonneg_left (log_increment k hk') hc)
    have he : (F (k + 1) - F k) / ((k+1 : ℕ) : ℝ) =
        F (k + 1) / ((k+1 : ℕ) : ℝ) - F k / (k : ℝ) +
          F k / (k : ℝ) * (1 / ((k+1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      <;> ring
    unfold harm at ih ⊢
    rw [Finset.sum_Ioc_succ_top hk, Nat.add_sub_cancel, he]
    linarith only [ih, hstep]

private theorem scale_top (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => k*n) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans (Nat.le_mul_of_pos_left n hk)

private theorem log_window (n : ℕ) (hn : 0 < n) :
    Real.log ((1000000*n : ℕ) : ℝ) - Real.log ((399999*n : ℕ) : ℝ) = width := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold width
  have hu : ((1000000*n : ℕ) : ℝ) ≠ 0 := by positivity
  have hl : ((399999*n : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Real.log_div hu hl]
  congr 1
  push_cast
  field_simp

/-- Only one direction of the asymptotic formula is needed. A uniform lower
bound on the harmonic windows cannot exceed the limiting log mass. -/
theorem mass_le {F : ℕ → ℝ} {ρ B : ℝ} (hr : 0 ≤ ρ)
    (h : Tendsto (fun n : ℕ => F n / (n : ℝ)) atTop (𝓝 ρ))
    (bound : ∀ᶠ n : ℕ in atTop, B ≤ harm F (399999*n) (1000000*n)) :
    B ≤ ρ * width := by
  by_contra! hbad
  let ε := (B - ρ * width) / 2
  have he : 0 < ε := by unfold ε; linarith only [hbad]
  have hc : 0 ≤ ρ + ε := add_nonneg hr he.le
  have hsmall : ∀ᶠ k : ℕ in atTop, F k / (k : ℝ) < ρ + ε :=
    h.eventually (gt_mem_nhds (show ρ < ρ + ε from lt_add_of_pos_right _ he))
  obtain ⟨K,hK⟩ := eventually_atTop.1 hsmall
  have ht := ((h.comp (scale_top 1000000 (by decide))).sub
    (h.comp (scale_top 399999 (by decide)))).add_const ((ρ + ε) * width)
  have hu : B ≤ ρ - ρ + (ρ + ε) * width := by
    refine ge_of_tendsto ht ?_
    filter_upwards [bound, eventually_ge_atTop K, eventually_ge_atTop (1 : ℕ)] with n hb hk hn
    have hlo : 0 < 399999*n := by omega
    have hhi : 399999*n ≤ 1000000*n := by omega
    have hp := partial_upper F hc hlo hhi (fun k hkn => (hK k (by omega)).le)
    rw [log_window n hn] at hp
    exact hb.trans hp
  have hw : width ≤ 1 := width_bound.trans (by norm_num)
  have hew : ε * width ≤ ε := mul_le_of_le_one_right he.le hw
  have heq : 2 * ε = B - ρ * width := by unfold ε; ring
  linarith only [hu, hew, heq, he]

/-- Scaled form, avoiding normalization of the large denominator. -/
theorem from_window {F : ℕ → ℝ} {D δ B : ℝ} (hD : 0 < D) (hd : 0 ≤ δ)
    (h : Tendsto (fun n : ℕ => F n / (n : ℝ)) atTop (𝓝 (δ/2)))
    (bound : ∀ᶠ n : ℕ in atTop, B ≤ D * harm F (399999*n) (1000000*n)) :
    B ≤ D * (δ/2) * width := by
  have ht : Tendsto (fun n : ℕ => (D * F n) / (n : ℝ)) atTop (𝓝 (D * (δ/2))) := by
    simpa only [mul_div_assoc] using h.const_mul D
  refine mass_le (F := fun n => D * F n) (by positivity) ht ?_
  filter_upwards [bound] with n hn
  unfold harm at hn ⊢
  rw [Finset.mul_sum] at hn
  refine hn.trans_eq (Finset.sum_congr rfl ?_)
  intro k _
  rw [← mul_sub, mul_div_assoc]

theorem forty_five {F : ℕ → ℝ} {D δ : ℝ} (hD : 0 < D) (hd : 0 ≤ δ)
    (h : Tendsto (fun n : ℕ => F n / (n : ℝ)) atTop (𝓝 (δ/2)))
    (bound : ∀ᶠ n : ℕ in atTop, 165/8 ≤ D * harm F (399999*n) (1000000*n)) :
    45 / D < δ := by
  have hu := from_window hD hd h bound
  have hmax := hu.trans (mul_le_mul_of_nonneg_left width_bound
    (show 0 ≤ D * (δ/2) by positivity))
  apply (div_lt_iff₀ hD).mpr
  linarith only [hmax]

/-- Open finite input. The paper's open upper endpoint suffices. -/
def HarmonicEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop,
    165/8 ≤ (2:ℝ)^(54590:ℕ) * harm H (399999*n) (1000000*n)

theorem improved_of_harmonic_estimate (bound : HarmonicEstimate) :
    ∃ δ : ℝ, 45 / (2:ℝ)^(54590:ℕ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,hd,hu,ht⟩ := CollatzDeltaOne.Positive.Trimmed.main
  have h : Tendsto share atTop (𝓝 δ) := ht
  exact ⟨δ, forty_five (by positivity) hd.le (odd_limit h) bound, hu, h⟩

#print axioms odd_limit
#print axioms improved_of_harmonic_estimate

open scoped Classical

private theorem A_diff {k : ℕ} (hk : 0 < k) :
    A k - A (k - 1) = if hit k then (1:ℝ) else 0 := by
  unfold A DensityCounts.count DensityCounts.members
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega), List.range_succ, List.filter_append,
    List.length_append]
  by_cases hh : hit k <;> simp [hh]

private theorem hit_even (k : ℕ) : hit (2*k) ↔ hit k := by
  have hm : CollatzDensity.ordinaryOrbit 1 (2*k) = k := by
    change (if (2*k) % 2 = 0 then (2*k)/2 else 3*(2*k)+1) = k
    rw [if_pos (by omega : (2*k) % 2 = 0)]
    omega
  unfold hit CollatzDensity.Predecessor
  constructor
  · rintro ⟨hp,t,ht⟩
    refine ⟨by omega, ?_⟩
    cases t with
    | zero => change 2*k = 1 at ht; omega
    | succ t =>
      change CollatzDensity.ordinaryOrbit (t + 1) (2*k) = 1 at ht
      rw [CollatzDensity.ordinaryOrbit_add t 1, hm] at ht
      exact ⟨t,ht⟩
  · rintro ⟨hp,t,ht⟩
    refine ⟨by omega,t+1,?_⟩
    rw [CollatzDensity.ordinaryOrbit_add, hm]
    exact ht

theorem H_diff {k : ℕ} (hk : 0 < k) :
    H k - H (k - 1) = if Odd k ∧ hit k then (1:ℝ) else 0 := by
  have hh := A_diff hk
  unfold H
  by_cases ho : Odd k
  · have hm : (k-1)/2 = k/2 := by rw [Nat.odd_iff] at ho; omega
    rw [hm]
    simp only [ho, true_and]
    linarith only [hh]
  · have he : k = 2*(k/2) := by rw [Nat.odd_iff] at ho; omega
    have hu : hit k ↔ hit (k/2) := (congrArg hit he).to_iff.trans (hit_even _)
    have hm : (k-1)/2 = k/2 - 1 := by omega
    have hq : 0 < k/2 := by omega
    simp only [hu] at hh
    rw [hm, if_neg (fun h => ho h.1)]
    linarith only [hh, A_diff hq]

/-- Open interval in the paper, specialized to N = 1,000,000 n. -/
def oddMass (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ioo (399999*n) (1000000*n)).filter (fun k => Odd k ∧ hit k),
    (1:ℝ) / k

theorem oddMass_le (n : ℕ) : oddMass n ≤ harm H (399999*n) (1000000*n) := by
  unfold oddMass harm
  calc
    _ ≤ ∑ k ∈ (Finset.Ioc (399999*n) (1000000*n)).filter (fun k => Odd k ∧ hit k),
        (1:ℝ) / k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hk
      obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl,hu.le⟩,hp⟩
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hp : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1
      rw [H_diff hp]
      by_cases hh : Odd k ∧ hit k <;> simp [hh]

/-- The outstanding estimate is now stated directly on ordinary starting integers. -/
theorem improved_of_odd_mass
    (bound : ∀ᶠ n : ℕ in atTop, 165/8 ≤ (2:ℝ)^(54590:ℕ) * oddMass n) :
    ∃ δ : ℝ, 45 / (2:ℝ)^(54590:ℕ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  apply improved_of_harmonic_estimate
  unfold HarmonicEstimate
  filter_upwards [bound] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_left (oddMass_le n) (by positivity))

#print axioms improved_of_odd_mass

end CollatzDeltaOne.HarmonicLimit
end
