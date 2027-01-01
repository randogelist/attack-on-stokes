import CollatzDeltaOne.PrimeTransfer.Prices.Starts

/-!
Pass from visits to individual receivers to a single harmonic window.
The hypotheses concern ordinary orbits and the affine weights of visits.
The window placement, success of the starts, and the absence of double
counting between receivers are consequences.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

/-- Each receiver reaches 1. No receiver lies strictly downstream of a
different one. For each fixed receiver, the terminal visits at all large
levels give a finite set of distinct odd starts with affine weights `w`.
The threshold for these visits may depend on the receiver. -/
structure VisitInput (R : Finset ℕ) : Prop where
  receivers : ∀ r ∈ R, 2^57 ≤ r ∧ hit r
  separate : ∀ r ∈ R, ∀ s ∈ R, CollatzDensity.Predecessor s r → r = s
  supply : ∀ r ∈ R, ∀ᶠ N : ℕ in atTop,
    ∃ (S : Finset ℕ) (w : ℕ → ℝ),
      0.13196807048 ≤ (3 * 2^65) * (∑ x ∈ S, w x) ∧
      ∀ x ∈ S, CollatzDensity.Predecessor r x ∧ x % 2 = 1 ∧
        (9/8 : ℝ) * r < w x * N ∧ w x * N ≤ (9/4 : ℝ) * r ∧
        ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (r : ℝ) = w x * x + θ

private theorem start_hits {r x : ℕ} (hr : hit r)
    (hx : CollatzDensity.Predecessor r x) : hit x := by
  obtain ⟨_, j, hj⟩ := hr
  obtain ⟨hp, i, hi⟩ := hx
  exact ⟨hp, j + i, by rw [CollatzDensity.ordinaryOrbit_add, hi, hj]⟩

private theorem unique_receiver {R : Finset ℕ} (h : VisitInput R)
    {r s x : ℕ} (hr : r ∈ R) (hs : s ∈ R)
    (hx : CollatzDensity.Predecessor r x) (hy : CollatzDensity.Predecessor s x) :
    r = s := by
  obtain ⟨_, i, hi⟩ := hx
  obtain ⟨_, j, hj⟩ := hy
  rcases le_total i j with hij | hji
  · refine h.separate r hr s hs ⟨(h.receivers r hr).2.1, j - i, ?_⟩
    rw [← hi, ← CollatzDensity.ordinaryOrbit_add, Nat.sub_add_cancel hij, hj]
  · symm
    refine h.separate s hs r hr ⟨(h.receivers s hs).2.1, i - j, ?_⟩
    rw [← hj, ← CollatzDensity.ordinaryOrbit_add, Nat.sub_add_cancel hji, hi]

/-- The ceiling for the word length controls its weight times the level.
An offset in [0,1] gives both endpoints and the reciprocal comparison. -/
private theorem affine_visit {r x N w θ : ℝ}
    (hr : 2^57 ≤ r) (hx : 0 < x)
    (hl : (9/8) * r < w * N) (hu : w * N ≤ (9/4) * r)
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (he : r = w * x + θ) :
    w * r⁻¹ ≤ x⁻¹ ∧ 4/9 * (1 - 1/2^57) * N ≤ x ∧ x < 8/9 * N := by
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hw : 0 < w := by
    by_contra! hn
    have hm := mul_nonpos_of_nonpos_of_nonneg hn hx.le
    norm_num at hr
    linarith only [hr, hm, he, h₁]
  refine ⟨?_, ?_, ?_⟩
  · rw [← div_eq_mul_inv, ← one_div x, div_le_div_iff₀ hrp hx]
    linarith only [he, h₀]
  · apply (mul_le_mul_iff_right₀ hw).mp
    rw [mul_left_comm w ((4/9 : ℝ) * (1 - 1/2^57))]
    norm_num at hr ⊢
    linarith only [hr, he, h₁, hu]
  · apply (mul_lt_mul_iff_right₀ hw).mp
    rw [mul_left_comm w (8/9 : ℝ)]
    linarith only [he, h₀, hl]

private def visitLevel (t : ℕ) : ℕ := 9 * right t / 4

private theorem placement {t x : ℕ} (ht : 3 ≤ t)
    (ha : (4/9 : ℝ) * (1 - 1/2^57) * visitLevel t ≤ x)
    (hb : (x : ℝ) < (8/9 : ℝ) * visitLevel t) :
    2 * (left t + 1) < x ∧ x ≤ 2 * (right t + 1) := by
  have h₁ : (9 : ℝ) * right t ≤ 4 * (visitLevel t : ℝ) + 3 := by
    exact_mod_cast (show 9 * right t ≤ 4 * visitLevel t + 3 by unfold visitLevel; omega)
  have h₂ : (4 : ℝ) * visitLevel t ≤ 9 * (right t : ℝ) := by
    exact_mod_cast (show 4 * visitLevel t ≤ 9 * right t by unfold visitLevel; omega)
  constructor
  · have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
    have hl : (2 : ℝ) * ((left t : ℝ) + 1) < x := by
      unfold left
      unfold right at h₁
      push_cast at h₁ ⊢
      norm_num at ha
      linarith only [ht', h₁, ha]
    exact_mod_cast hl
  · have hu : (x : ℝ) ≤ 2 * ((right t : ℝ) + 1) := by
      linarith only [hb, h₂]
    exact_mod_cast hu

/-- The simultaneous lower bound uses the union of the individual visit
sets at level `⌊9 * right t / 4⌋`. -/
theorem visits (R : Finset ℕ) (h : VisitInput R) :
    ∀ᶠ t in atTop, 0.13196807048 * reciprocal R / (3*2^65) ≤ window t := by
  classical
  have hlim : Tendsto visitLevel atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ visitLevel t by
      unfold visitLevel right
      omega) tendsto_id
  have hall : ∀ᶠ t : ℕ in atTop, ∀ r ∈ R, ∃ S : Finset ℕ,
      0.13196807048 * (r : ℝ)⁻¹ / (3*2^65) ≤ reciprocal S ∧
      ∀ x ∈ S, CollatzDensity.Predecessor r x ∧ hit x ∧ x % 2 = 1 ∧
        2 * (left t + 1) < x ∧ x ≤ 2 * (right t + 1) := by
    rw [eventually_all_finset]
    intro r hr
    filter_upwards [eventually_ge_atTop 3, hlim.eventually (h.supply r hr)] with t ht ht'
    obtain ⟨S, w, hm, hS⟩ := ht'
    have hsize : (2 : ℝ)^57 ≤ r := by exact_mod_cast (h.receivers r hr).1
    have hpoint : ∀ x ∈ S, w x * (r : ℝ)⁻¹ ≤ (x : ℝ)⁻¹ ∧
        2 * (left t + 1) < x ∧ x ≤ 2 * (right t + 1) := by
      intro x hx
      obtain ⟨hp, _, hl, hu, θ, h₀, h₁, he⟩ := hS x hx
      have hxp : (0 : ℝ) < x := by exact_mod_cast hp.1
      obtain ⟨hw, ha, hb⟩ := affine_visit hsize hxp hl hu h₀ h₁ he
      exact ⟨hw, placement ht ha hb⟩
    refine ⟨S, ?_, ?_⟩
    · have hmass : 0.13196807048 / ((3 : ℝ)*2^65) ≤ ∑ x ∈ S, w x := by
        rw [div_le_iff₀ (by positivity)]
        exact hm.trans_eq (mul_comm _ _)
      calc
        _ = 0.13196807048 / ((3 : ℝ)*2^65) * (r : ℝ)⁻¹ := by ring
        _ ≤ (∑ x ∈ S, w x) * (r : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hmass (by positivity)
        _ = ∑ x ∈ S, w x * (r : ℝ)⁻¹ := by rw [sum_mul]
        _ ≤ reciprocal S := sum_le_sum fun x hx => (hpoint x hx).1
    · intro x hx
      have hp := (hS x hx).1
      exact ⟨hp, start_hits (h.receivers r hr).2 hp, (hS x hx).2.1, (hpoint x hx).2⟩
  filter_upwards [hall] with t ht
  choose! S hb hs using ht
  have hd : Set.PairwiseDisjoint (↑R : Set ℕ) S := by
    intro r hr s hs' hrs
    apply Finset.disjoint_left.mpr
    intro x hxr hxs
    exact hrs (unique_receiver h hr hs' (hs r hr x hxr).1 (hs s hs' x hxs).1)
  refine le_trans ?_ (starts_le_window t (R.biUnion S) (by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hx
    exact (hs r hr x hxr).2))
  unfold reciprocal
  rw [sum_biUnion hd, mul_sum, sum_div]
  exact sum_le_sum fun r hr => hb r hr

#print axioms visits

end CollatzDeltaOne.PrimeTransfer.Prices
end
