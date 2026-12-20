import FRONTIER_PRIME.Spine.ThreeForms

/-! A common level for every admissible multiplier pair in a window. -/

set_option autoImplicit false

namespace FrontierPrime.TW

private theorem scale_root {X : ℕ} (hX : 2 ^ 60 ≤ X) :
    ∃ K : ℕ, 2 ≤ K ∧ K ^ 60 ≤ X ∧ X < (K + 1) ^ 60 := by
  let s := (Finset.range (X + 1)).filter (fun k : ℕ => k ^ 60 ≤ X)
  have hmem (t : ℕ) (ht : 1 ≤ t) (hp : t ^ 60 ≤ X) : t ∈ s := by
    have ht' : t ≤ t ^ 60 := by
      simpa only [pow_one] using pow_le_pow_right₀ ht (by decide : (1 : ℕ) ≤ 60)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ht'.trans hp)), hp⟩
  have ht : 2 ∈ s := hmem 2 (by decide) hX
  have hne : s.Nonempty := ⟨2, ht⟩
  let K := s.max' hne
  have hk : 2 ≤ K := Finset.le_max' s 2 ht
  have hm : K ∈ s := Finset.max'_mem s hne
  have hp : K ^ 60 ≤ X := (Finset.mem_filter.mp hm).2
  refine ⟨K, hk, hp, ?_⟩
  by_contra h
  have hs : K + 1 ∈ s := hmem (K + 1) (Nat.succ_pos _) (not_lt.mp h)
  have hbad : K + 1 ≤ K := Finset.le_max' s (K + 1) hs
  omega

private theorem scale_log_bounds {X K : ℕ} (hx : 1 ≤ X) (hk : 2 ≤ K)
    (hnext : X < (K + 1) ^ 60) :
    Real.log (X : ℝ) ≤ 60 * Real.log ((K : ℝ) + 1) ∧
      Real.log (X : ℝ) ≤ (K : ℝ) ^ 7 := by
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  have hk' : (2 : ℝ) ≤ K := by exact_mod_cast hk
  have hup : (X : ℝ) ≤ ((K : ℝ) + 1) ^ 60 := by exact_mod_cast hnext.le
  have hlog := Real.log_le_log hx' hup
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hstep : Real.log ((K : ℝ) + 1) ≤ (K : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (K : ℝ) + 1 by positivity)
    linarith
  have h6 : (60 : ℝ) ≤ (K : ℝ) ^ 6 :=
    (show (60 : ℝ) ≤ (2 : ℝ) ^ 6 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hk' 6)
  refine ⟨hlog, hlog.trans ?_⟩
  calc
    60 * Real.log ((K : ℝ) + 1) ≤ 60 * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ ≤ (K : ℝ) ^ 6 * (K : ℝ) :=
      mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg K)
    _ = (K : ℝ) ^ 7 := by ring

private theorem scale_price {a : ℕ} (ha : 2 ≤ a) : 1 / (a : ℝ) ≤ price a := by
  have ha0 : 0 < a := by omega
  have ht : 0 < (a.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha0)
  have hq : (1 : ℝ) ≤ (a : ℝ) / (a.totient : ℝ) := by
    apply (one_le_div ht).mpr
    exact_mod_cast Nat.totient_le a
  have hu : 1 ≤ U a :=
    (show 1 ≤ W a from one_le_pow₀ hq).trans (le_add_of_nonneg_right (W_nonneg _))
  exact div_le_div_of_nonneg_right hu (Nat.cast_nonneg a)

private theorem scale_pair {X a b : ℕ} (hl : 4 ≤ Real.log (X : ℝ))
    (hab : (a, b) ∈ multiplierPairs (cap X)) :
    1 / (2 * Real.log (X : ℝ) ^ 3) ≤ price a * price b := by
  obtain ⟨⟨ha, _⟩, ⟨hb, _⟩, hp, _⟩ := mem_multiplierPairs.mp hab
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hp' : (a : ℝ) * (b : ℝ) ≤ (cap X : ℝ) := by exact_mod_cast hp
  have hc : (cap X : ℝ) ≤ 2 * Real.log (X : ℝ) ^ 3 := by
    have hu : (cap X : ℝ) < Real.log (X : ℝ) ^ 3 + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0 ≤ Real.log (X : ℝ)) 3)
    have hcube : 1 ≤ Real.log (X : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  calc
    _ ≤ 1 / ((a : ℝ) * (b : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos ha0 hb0) (hp'.trans hc)
    _ = 1 / (a : ℝ) * (1 / (b : ℝ)) := by rw [div_mul_div_comm, one_mul]
    _ ≤ _ := mul_le_mul (scale_price ha) (scale_price hb) (by positivity) (price_nonneg a)

private theorem scale_numeric {x k L z : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hL : 0 < L) (hlk : L ≤ k ^ 7) (hkx : k ^ 60 ≤ x)
    (hz : 1 / (2 * L ^ 3) ≤ z) :
    10 * k ^ 18 ≤ 20 * (x / L ^ 3 * z) := by
  have hprod : k ^ 18 * L ^ 6 ≤ x := by
    calc
      _ ≤ k ^ 18 * (k ^ 7) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hlk 6) (pow_nonneg hk 18)
      _ = k ^ 60 := by ring
      _ ≤ x := hkx
  have hbase : k ^ 18 ≤ x / L ^ 6 := (le_div_iff₀ (pow_pos hL 6)).mpr hprod
  calc
    _ ≤ 10 * (x / L ^ 6) := mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = 20 * (x / L ^ 3 * (1 / (2 * L ^ 3))) := by
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz (div_nonneg hx (pow_nonneg hL.le 3))) (by norm_num)

/-- The level is the cube of the integer sixtieth root. The bound
`log X ≤ 60 K ≤ K^7` pays for all six logarithmic powers in the error. -/
theorem scales : ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ K : ℕ,
    1 ≤ K ∧ (K ^ 3) ^ 20 ≤ X ∧ 4 ≤ Real.log (X : ℝ) ∧
    Real.log (X : ℝ) ≤ 60 * Real.log ((K : ℝ) + 1) ∧
    ∀ a b : ℕ, (a, b) ∈ multiplierPairs (cap X) →
      10 * (K : ℝ) ^ 18 ≤ 20 * tripleCost X a b := by
  obtain ⟨M, hM⟩ := large_log
  refine ⟨max M (2 ^ 60), ?_⟩
  intro X hx
  obtain ⟨hx1, hl⟩ := hM X ((le_max_left _ _).trans hx)
  obtain ⟨K, hk, hp, hnext⟩ := scale_root ((le_max_right _ _).trans hx)
  obtain ⟨hlog, hlk⟩ := scale_log_bounds hx1 hk hnext
  refine ⟨K, le_trans (by decide : 1 ≤ 2) hk, ?_, hl, hlog, ?_⟩
  · rw [← pow_mul]
    exact hp
  intro a b hab
  have hp' : (K : ℝ) ^ 60 ≤ (X : ℝ) := by exact_mod_cast hp
  have hl' : 0 < Real.log (X : ℝ) := by linarith
  exact scale_numeric (Nat.cast_nonneg X) (Nat.cast_nonneg K) hl' hlk hp'
    (scale_pair hl hab)

end FrontierPrime.TW
