import CollatzDeltaOne.CountRoutes.Native.Tilt.Spine.Step

/-!
Compare two choices of representatives at precision R. A word of weight
at most R has unchanged legality. For a heavier word, its legal indices
occupy at most one class modulo 3^R. Summing this interval count with the
weight moment at 3/2 controls the change in the initial average.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined.CountRoutesTilt
open CollatzDeltaOne.Positive.Effective
open Finset CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private def wordMass (T : ℕ) {m : ℕ} (z : ℕ → ℕ) (w : Word m) : ℝ :=
  ∑ y ∈ range (3^T), if Legal (z y) w then (3:ℝ)^wt w / 2^m else 0

private theorem sum_words (T m : ℕ) (z : ℕ → ℕ) :
    (∑ y ∈ range (3^T), mass (good m) (z y)) =
      ∑ w ∈ good m, wordMass T z w := by
  unfold mass wordMass
  rw [sum_comm]

/-- In the high-weight case only the first R ternary digits are used.
The quotient on the original indices is injective on the legal set. -/
private theorem high_word {T R m : ℕ} (hm : m ≤ T)
    {z : ℕ → ℕ} (hz : ∀ y, z y ≡ y [MOD 3^R])
    {w : Word m} (hr : R ≤ wt w) :
    wordMass T z w ≤ (3:ℝ)^T / 3^R * (3^wt w / 2^m) := by
  let S := (range (3^T)).filter fun y => Legal (z y) w
  let f (y : ℕ) := y / 3^R
  have ht : R ≤ T := hr.trans ((wt_le w).trans hm)
  have legal (y : ℕ) (hy : y ∈ S) : 2^m*y ≡ offset w [MOD 3^R] := by
    have h : 2^m*z y ≡ offset w [MOD 3^wt w] := (mem_filter.mp hy).2
    exact ((hz y).symm.mul_left (2^m)).trans (h.of_dvd (pow_dvd_pow (3:ℕ) hr))
  have hi : Set.InjOn f (↑S : Set ℕ) := by
    intro x hx y hy he
    change x / 3^R = y / 3^R at he
    have hc : Nat.Coprime (3^R) (2^m) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    have heq : x % 3^R = y % 3^R :=
      Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
        ((legal x hx).trans (legal y hy).symm)
    calc
      _ = x % 3^R + 3^R * (x / 3^R) := (Nat.mod_add_div _ _).symm
      _ = y % 3^R + 3^R * (y / 3^R) := by rw [he, heq]
      _ = _ := Nat.mod_add_div _ _
  have hs : S.image f ⊆ range (3^(T-R)) := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    apply mem_range.mpr
    unfold f
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel ht]
    exact mem_range.mp (mem_filter.mp hy).1
  have hcard := card_le_card hs
  rw [card_image_of_injOn hi, card_range] at hcard
  have hc : (S.card:ℝ) ≤ (3:ℝ)^(T-R) := by exact_mod_cast hcard
  have hlim : (S.card:ℝ) ≤ (3:ℝ)^T / 3^R := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (3:ℝ)^R)).trans_eq ?_
    rw [← pow_add, Nat.sub_add_cancel ht]
  unfold wordMass
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hlim (by positivity)

private def momentCost (T R m : ℕ) : ℝ :=
  (3:ℝ)^T / 3^R * (2^(3*T/5+3) / 2^m)

private theorem word_shift {T R m : ℕ} (hm : m ≤ T)
    {z x : ℕ → ℕ} (hz : ∀ y, z y ≡ y [MOD 3^R]) (hx : ∀ y, x y ≡ y [MOD 3^R])
    (w : Word m) (hw : w ∈ good m) :
    wordMass T z w ≤ wordMass T x w + momentCost T R m * (3/2:ℝ)^wt w := by
  by_cases hr : wt w ≤ R
  · have he : wordMass T z w = wordMass T x w := by
      unfold wordMass
      refine sum_congr rfl ?_
      intro y _
      have h := (hz y).trans (hx y).symm
      have hh := (h.of_dvd (pow_dvd_pow (3:ℕ) hr)).mul_left (2^m)
      have hl : Legal (z y) w ↔ Legal (x y) w :=
        ⟨fun h₁ => hh.symm.trans h₁, fun h₂ => hh.trans h₂⟩
      simp only [hl]
    rw [he]
    exact le_add_of_nonneg_right (by unfold momentCost; positivity)
  · have hx0 : 0 ≤ wordMass T x w := by
      unfold wordMass
      exact sum_nonneg fun _ _ => by split <;> positivity
    have hb : 5*wt w ≤ 3*m+15 := good_bound (mem_filter.mp hw).2
    have hw' : wt w ≤ 3*T/5+3 := by omega
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw'
    refine le_trans ?_ (le_add_of_nonneg_left hx0)
    refine (high_word hm hz (w := w) (lt_of_not_ge hr).le).trans ?_
    calc
      _ = (3:ℝ)^T / 3^R * (2^wt w / 2^m) * (3/2)^wt w := by
        have he : (3:ℝ)^wt w = 2^wt w * (3/2)^wt w := by
          rw [← mul_pow, show (2:ℝ)*(3/2) = 3 by norm_num]
        rw [he]
        ring
      _ ≤ _ := by
        unfold momentCost
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity))
            (by positivity)) (by positivity)

private theorem moment_total {T R m : ℕ} (hm : m ≤ T)
    (hs : 1000 * (2:ℝ)^(3*T/5+3) * (5/4)^T ≤ 3^R) :
    (∑ w ∈ good m, momentCost T R m * (3/2:ℝ)^wt w) ≤ (3:ℝ)^T / 1000 := by
  calc
    _ ≤ ∑ w : Word m, momentCost T R m * (3/2:ℝ)^wt w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => by unfold momentCost; positivity)
    _ = (3:ℝ)^T / 3^R * 2^(3*T/5+3) * (5/4)^m := by
      rw [← mul_sum, weight_moment]
      have he : (1+(3:ℝ)/2)^m = 2^m * (5/4)^m := by
        rw [← mul_pow, show (2:ℝ)*(5/4) = 1+3/2 by norm_num]
      rw [he]
      unfold momentCost
      field_simp <;> ring
    _ ≤ (3:ℝ)^T / 3^R * 2^(3*T/5+3) * (5/4)^T :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) hm)
        (by positivity)
    _ = (3:ℝ)^T / (1000*3^R) * (1000 * 2^(3*T/5+3) * (5/4)^T) := by
      field_simp <;> ring
    _ ≤ (3:ℝ)^T / (1000*3^R) * 3^R := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp <;> ring

/-- Both lifts agree with the index modulo 3^R. Exchange the last
two arguments for the other direction of the estimate. -/
theorem early_shift {T R m : ℕ} (hm : m ≤ T)
    (hs : 1000 * (2:ℝ)^(3*T/5+3) * (5/4)^T ≤ 3^R)
    {z x : ℕ → ℕ} (hz : ∀ y, z y ≡ y [MOD 3^R]) (hx : ∀ y, x y ≡ y [MOD 3^R]) :
    (∑ y ∈ range (3^T), mass (good m) (z y)) ≤
      (∑ y ∈ range (3^T), mass (good m) (x y)) + (3:ℝ)^T / 1000 := by
  rw [sum_words T m z, sum_words T m x]
  refine le_trans ?_ (add_le_add (le_refl _) (moment_total hm hs))
  rw [← sum_add_distrib]
  exact sum_le_sum (word_shift hm hz hx)

end CollatzDeltaOne.Positive.Windows.Refined.CountRoutesTilt
end
