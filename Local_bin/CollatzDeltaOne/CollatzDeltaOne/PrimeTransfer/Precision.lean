import CollatzDeltaOne.PrimeTransfer.Pairs
import CollatzDeltaOne.PrimeTransfer.Component.OrdinaryGap

/-! Quantitative consequences for the prime and ordinary pairing tests.
The ordinary pairing limits and prime transfer remain explicit hypotheses. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Precision
open Filter Topology CollatzDeltaOne.Positive
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option exponentiation.threshold 80
set_option maxRecDepth 8192

theorem limits {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    Center.bound ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨_,d,hl,hu,ht⟩ := Center.density
  have he := tendsto_nhds_unique ht hd
  subst d
  exact ⟨hl,hu⟩

/-- J is half the probability of disagreement between two independent rows. -/
def J (P Q : Lists) (m : ℕ) : ℝ := pairError P Q m / 2

theorem half_limit {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {P Q : Lists} (hne : Populated P Q) (h : Transfer P Q (1-δ)) :
    Tendsto (J P Q) atTop (𝓝 ((1-δ)*δ)) := by
  obtain ⟨hl,hu⟩ := limits hd
  have hp := Center.density.1.trans_le hl
  have ht := (pair_limit (sub_nonneg.mpr hu) (by linarith only [hp]) hne h).div_const 2
  rw [show 2*(1-δ)*(1-(1-δ))/2 = (1-δ)*δ by ring] at ht
  exact ht

theorem precision {δ ε : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {P Q : Lists} (hne : Populated P Q) (h : Transfer P Q (1-δ))
    (hsmall : liminf (J P Q) atTop ≤ Center.bound * ε) :
    1-δ ≤ ε := by
  rw [(half_limit hd hne h).liminf_eq] at hsmall
  obtain ⟨hl,hu⟩ := limits hd
  apply le_of_mul_le_mul_left _ Center.density.1
  rw [mul_comm Center.bound (1-δ)]
  exact (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)).trans hsmall

theorem branch {δ ε : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {P Q : Lists} (hne : Populated P Q) (h : Transfer P Q (1-δ))
    (hε : ε < Center.bound)
    (hsmall : liminf (J P Q) atTop ≤ ε*(1-ε)) :
    1-δ ≤ ε := by
  rw [(half_limit hd hne h).liminf_eq] at hsmall
  by_contra! hbig
  have hh := mul_pos (sub_pos.mpr hbig) (sub_pos.mpr (hε.trans_le (limits hd).1))
  linarith only [hsmall,hh]

def gap (N : ℕ) : ℝ := 1 / ((Component.scale Center.start * N : ℕ) : ℝ)

private theorem compare_scale {T N : ℕ} (hN : 0 < N) :
    1 / ((Component.scale T * N : ℕ) : ℝ) ≤
      Positive.floorAt (Positive.TowardOne.Median.rank T) := by
  let r := Positive.TowardOne.Median.rank T
  have hm : 16 * (2:ℕ)^(2*3^(r-1)) ≤ Component.scale T * N := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ hN)
    unfold Component.scale
    exact Nat.mul_le_mul (by decide)
      ((Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 5) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1)))))
  have hn : 16 * (2:ℝ)^(2*3^(r-1)) ≤ ((Component.scale T * N : ℕ):ℝ) := by
    exact_mod_cast hm
  have hd : drift ≤ 1 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  rw [Positive.floorAt, le_div_iff₀ drift_pos]
  exact (mul_le_of_le_one_right (by positivity) hd).trans
    (one_div_le_one_div_of_le (by positivity) hn)

private theorem both_at {T n N : ℕ} {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    (hr : Component.Reserve T) (hl : Positive.floorAt (Positive.TowardOne.Median.rank T) ≤ δ)
    (ht : δ ≤ 1) (hn : 0 < n) (hu : n ≤ N)
    (hb : ¬ CollatzDensity.OrdinaryTerminates n) :
    1 / ((Component.scale T * N : ℕ) : ℝ) ≤ 1-δ ∧
    1 / ((Component.scale T * N : ℕ) : ℝ) ≤ δ := by
  have hN := hn.trans_le hu
  refine ⟨?_, (compare_scale (T := T) hN).trans hl⟩
  have hsc : 0 < Component.scale T := by unfold Component.scale; positivity
  have hp : (0:ℝ) < ((Component.scale T * N : ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hsc hN)
  rw [div_le_iff₀ hp, mul_comm]
  exact (Component.deficit hr hn hb hd).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hu))
      (sub_nonneg.mpr ht))

/-- A bad start through N forces both fates to have density at least gap N. -/
theorem both_sides {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {n N : ℕ} (hn : 0 < n) (hu : n ≤ N)
    (hb : ¬ CollatzDensity.OrdinaryTerminates n) :
    gap N ≤ 1-δ ∧ gap N ≤ δ :=
  both_at hd Center.reserve (limits hd).1 (limits hd).2 hn hu hb

private theorem product_lower {g d : ℝ} (h : g ≤ 1-d ∧ g ≤ d) :
    g*(1-g) ≤ (1-d)*d := by
  linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem sharp_gap {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {n N : ℕ} (hn : 0 < n) (hu : n ≤ N)
    (hb : ¬ CollatzDensity.OrdinaryTerminates n)
    {P Q : Lists} (hne : Populated P Q) (h : Transfer P Q (1-δ)) :
    gap N * (1-gap N) ≤ liminf (J P Q) atTop := by
  rw [(half_limit hd hne h).liminf_eq]
  exact product_lower (both_sides hd hn hu hb)

/-- Reconstruction uses the two separate ordinary-clock limits. -/
theorem reconstruction {δ : ℝ} {central delayed : ℕ → ℝ}
    (hc : Tendsto central atTop (𝓝 ((1-(1-δ)^2)/2)))
    (hl : Tendsto delayed atTop (𝓝 (2*(1-δ)*δ))) :
    Tendsto (fun m => 2 * central m - delayed m / 2) atTop (𝓝 δ) := by
  have h := (hc.const_mul 2).sub (hl.div_const 2)
  rw [show 2*((1-(1-δ)^2)/2) - 2*(1-δ)*δ/2 = δ by ring] at h
  exact h

#print axioms precision
#print axioms branch
#print axioms sharp_gap
#print axioms reconstruction
end CollatzDeltaOne.PrimeTransfer.Precision
end
