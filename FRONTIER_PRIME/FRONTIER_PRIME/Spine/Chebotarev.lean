import FRONTIER_PRIME.Spine.Kummer

/-!
The analytic input counts ordinary divisibility progressions among the split
candidates. The sieve needs centered *pair moments*. This file converts one
to the other, including the normalization at d = e = 1.
-/
noncomputable section
namespace FrontierPrime

def progressionCount (X m n : ℕ) : ℝ :=
  ∑ t ∈ splitRange X m, if n ∣ t then (1 : ℝ) else 0

/-- An arithmetic distribution estimate before any Selberg weights are chosen.
The center Y is the same at every modulus and every level for the fixed X,m.
The expected center on paper is the Li increment divided by the field degree. -/
def UniformSplitCount : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ m : ℕ, eligible X m → ∃ Y : ℝ, Y ≤ B * splitScale X m ∧
      ∀ J : ℕ, 1 ≤ J → J^20 ≤ X →
      ∀ d e : ℕ, goodIndex m J d → goodIndex m J e →
      (J : ℝ)^4 * |progressionCount X m (Nat.lcm d e) - Y * splitDensity d e|
        ≤ B * (unitCost 2 X / (m : ℝ))

/-- The outstanding analytic implication. The zero law alone is the CX.
This implication must be proved, including field arithmetic and uniform errors. -/
def EffectiveSplitting : Prop := KummerLaw → UniformSplitCount

theorem pairMoment_eq_progression {X m J d e : ℕ} (hj : 1 ≤ J)
    (hjX : J^20 ≤ X) (hd : d ≤ J) (he : e ≤ J) :
    pairMoment (splitRange X m) id d e = progressionCount X m (Nat.lcm d e) := by
  have hj' : J ≤ X := by
    refine le_trans ?_ hjX
    simpa only [pow_one] using pow_le_pow_right₀ hj (by decide : (1:ℕ) ≤ 20)
  unfold pairMoment progressionCount
  refine Finset.sum_congr rfl ?_
  intro t ht
  have hxt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1
  have hdt := lt_of_le_of_lt (hd.trans hj') hxt
  have het := lt_of_le_of_lt (he.trans hj') hxt
  have hf (k : ℕ) (hk : k < t) :
      trial id k t = if k ∣ t then (1 : ℝ) else 0 := by
    by_cases h : k = 1
    · simp [trial, h]
    · simp [trial, h, hk]
  rw [hf d hdt, hf e het]
  by_cases h : d ∣ t <;> by_cases k : e ∣ t <;> simp [Nat.lcm_dvd_iff, h, k]

private theorem raw_le_price {X m : ℕ} (hm : 1 ≤ m) (hl : 4 ≤ Real.log (X : ℝ)) :
    unitCost 2 X / (m : ℝ) ≤ splitCost X m := by
  have ht : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hq : (1 : ℝ) ≤ (m : ℝ) / (m.totient : ℝ) := by
    apply (one_le_div ht).mpr
    exact_mod_cast Nat.totient_le m
  have h1 : 1 ≤ U m :=
    (show 1 ≤ W m from one_le_pow₀ hq).trans (le_add_of_nonneg_right (W_nonneg _))
  unfold splitCost price
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (unitCost_nonneg hl _) h1) (Nat.cast_nonneg _)

private theorem raw_le_scale {X m : ℕ} (hm : 1 ≤ m) (hl : 4 ≤ Real.log (X : ℝ)) :
    unitCost 2 X / (m : ℝ) ≤ splitScale X m := by
  have ht : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hL : 0 < Real.log (X : ℝ) := by linarith
  have hL2 : Real.log (X : ℝ) ≤ Real.log (X : ℝ)^2 := by nlinarith
  calc
    _ = (X : ℝ) / (Real.log (X : ℝ)^2 * (m : ℝ)) := by unfold unitCost; rw [div_div]
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hL ht)
      (mul_le_mul hL2 (by exact_mod_cast Nat.totient_le m) ht.le (sq_nonneg _))

private theorem centered_error {a Y M g R L : ℝ} (hl : 0 ≤ L)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (ha : L * |a - Y*g| ≤ R)
    (hm : L * |M - Y| ≤ R) : L * |a - M*g| ≤ 2*R := by
  calc
    _ = L * |(a - Y*g) + (Y-M)*g| := by
      rw [show (a - Y*g) + (Y-M)*g = a - M*g by ring]
    _ ≤ L * (|a - Y*g| + |(Y-M)*g|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hl
    _ ≤ L * (|a - Y*g| + |M-Y|) := by
      rw [abs_mul, abs_of_nonneg hg, abs_sub_comm Y M]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hg1)) hl
    _ ≤ 2*R := by rw [mul_add, two_mul]; exact add_le_add ha hm

private theorem density_range {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    0 ≤ splitDensity d e ∧ splitDensity d e ≤ 1 := by
  have ht : (1 : ℝ) ≤ ((Nat.lcm d e).totient : ℝ) := by
    exact_mod_cast (show 1 ≤ (Nat.lcm d e).totient from
      Nat.totient_pos.mpr (Nat.lcm_pos hd he))
  unfold splitDensity
  rw [← one_div]
  have ht0 : (0 : ℝ) < ((Nat.lcm d e).totient : ℝ) := by linarith
  exact ⟨by positivity, (div_le_one ht0).mpr ht⟩

theorem progressions_of_uniform (h : UniformSplitCount) : SplitProgressions := by
  obtain ⟨B,hB,N,hu⟩ := h
  obtain ⟨A,hA⟩ := large_log
  refine ⟨2*B, by positivity, max N A, ?_⟩
  intro X hx m hm
  obtain ⟨hx1,hl⟩ := hA X ((le_max_right _ _).trans hx)
  obtain ⟨Y,hy,he⟩ := hu X ((le_max_left _ _).trans hx) m hm
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm.1
  have hbase (J : ℕ) (hj : 1 ≤ J) (hjX : J^20 ≤ X) :
      (J : ℝ)^4 * |splitSize X m - Y| ≤ B * (unitCost 2 X / (m : ℝ)) := by
    have hg : goodIndex m J 1 := by simp [goodIndex, hj]
    simpa [progressionCount, splitDensity, splitSize] using he J hj hjX 1 1 hg hg
  constructor
  · have hh := hbase 1 le_rfl (by simpa using hx1)
    rw [Nat.cast_one, one_pow, one_mul] at hh
    have ht := ((le_abs_self _).trans hh).trans
      (mul_le_mul_of_nonneg_left (raw_le_scale hm1 hl) hB.le)
    linarith only [ht,hy]
  · intro J hj hjX d e hd he'
    unfold residual
    rw [pairMoment_eq_progression hj hjX hd.2.1 he'.2.1]
    obtain ⟨hg,hg1⟩ := density_range hd.1 he'.1
    refine (centered_error (by positivity : 0 ≤ (J : ℝ)^4) hg hg1
      (he J hj hjX d e hd he') (hbase J hj hjX)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (raw_le_price hm1 hl) (by positivity)

end FrontierPrime
end
