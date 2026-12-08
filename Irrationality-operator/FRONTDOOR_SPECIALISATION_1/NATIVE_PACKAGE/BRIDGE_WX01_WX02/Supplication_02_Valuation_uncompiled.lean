import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX01_WX02.Supplication_01_Source_uncompiled
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Log

/-!
WX01.4. The deepest possible denominator layer of the literal weight-seven
source. For p >= 11 and K >= p, a = log_p K is the largest possible
valuation of a positive integer denominator index <= K.
A nonzero diagonal term reaches valuation -7a precisely at p^a | n+1;
a nonzero off-diagonal term reaches it precisely when also p^a | gap.
-/
noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation1.WX01

def depth (p K : ℕ) : ℕ := Nat.log p K

def scale (p K : ℕ) : ℕ := p ^ depth p K

theorem scale_pos {p K : ℕ} (hp : 0 < p) : 0 < scale p K := by
  exact pow_pos hp _

theorem scale_le {p K : ℕ} (hK : K ≠ 0) : scale p K ≤ K :=
  Nat.pow_log_le_self p hK

theorem depth_pos {p K : ℕ} (hp : 1 < p) (hK : p ≤ K) :
    0 < depth p K := Nat.log_pos hp hK

theorem natVal_le_depth (p K n : ℕ) (hn : n ≤ K) :
    padicValNat p n ≤ depth p K :=
  (padicValNat_le_nat_log n).trans (Nat.log_mono_right hn)

theorem K_lt_next_scale {p K : ℕ} (hp : 1 < p) :
    K < p * scale p K := by
  by_cases hK : K = 0
  · subst K
    exact Nat.mul_pos (by omega) (scale_pos (by omega))
  · have h : K < p ^ (Nat.log p K + 1) :=
      (Nat.log_lt_iff_lt_pow hp hK).mp (Nat.lt_succ_self _)
    simpa [scale, depth, pow_succ, Nat.mul_comm] using h

theorem poleTerm_diag_val {p : ℕ} [Fact p.Prime] (r n : ℕ)
    (hn : n < r) :
    padicValRat p (poleTerm r r n) =
      -(7 * (padicValNat p (n+1) : ℤ)) := by
  rw [poleTerm_diag r n hn, padicValRat.neg, one_div,
    padicValRat.inv, padicValRat.pow, padicValRat.of_nat]

theorem poleTerm_off_val {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (r t n : ℕ) (hrt : r ≠ t)
    (hn : min r t ≤ n ∧ n < max r t) :
    padicValRat p (poleTerm r t n) =
      -((padicValNat p (gap r t) : ℤ) +
        6 * (padicValNat p (n+1) : ℤ)) := by
  have hdQ : (gap r t : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (gap_pos hrt))
  have hnQ : (((n+1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h6ne : (6 : ℚ) ≠ 0 := by norm_num
  have hp6 : ¬ p ∣ 6 := by
    intro h
    have h' := Nat.le_of_dvd (by decide : 0 < 6) h
    omega
  have h6 : padicValRat p (6 : ℚ) = 0 := by
    change padicValRat p ((6 : ℕ) : ℚ) = 0
    simp only [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hp6, Nat.cast_zero]
  rw [poleTerm_off r t n hrt hn, one_div, padicValRat.inv,
    padicValRat.mul (mul_ne_zero h6ne hdQ) (pow_ne_zero _ hnQ),
    padicValRat.mul h6ne hdQ, padicValRat.pow, h6]
  simp only [padicValRat.of_nat, zero_add]

/-- Every nonzero source term has valuation at least -7a. -/
theorem poleTerm_val_ge {p K r t n : ℕ}
    (hp : Nat.Prime p) (hp11 : 11 ≤ p) (hr : r ≤ K) (ht : t ≤ K)
    (hn : n < K) (hterm : poleTerm r t n ≠ 0) :
    -(7 * (depth p K : ℤ)) ≤ padicValRat p (poleTerm r t n) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hvn := natVal_le_depth p K (n+1) (by omega)
  by_cases hrt : r = t
  · subst t
    rw [poleTerm_diag_val r n (poleTerm_diag_active hterm)]
    omega
  · have hvd := natVal_le_depth p K (gap r t) (gap_le hr ht)
    rw [poleTerm_off_val hp11 r t n hrt (poleTerm_off_active hrt hterm)]
    omega

/-- Equality in the bound is exactly the deepest prime-power denominator
condition. It is not inferred from reduction of an arbitrary rational sum. -/
theorem poleTerm_at_depth_iff {p K r t n : ℕ}
    (hp : Nat.Prime p) (hp11 : 11 ≤ p) (hr : r ≤ K) (ht : t ≤ K)
    (hn : n < K) (hterm : poleTerm r t n ≠ 0) :
    padicValRat p (poleTerm r t n) = -(7 * (depth p K : ℤ)) ↔
      scale p K ∣ n+1 ∧ (r = t ∨ scale p K ∣ gap r t) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hvn := natVal_le_depth p K (n+1) (by omega)
  by_cases hrt : r = t
  · subst t
    rw [poleTerm_diag_val r n (poleTerm_diag_active hterm)]
    simp only [eq_self, true_or, and_true, scale]
    rw [padicValNat_dvd_iff_le (p := p) (a := n+1) (by omega)]
    omega
  · have hvd := natVal_le_depth p K (gap r t) (gap_le hr ht)
    have hd : gap r t ≠ 0 := Nat.ne_of_gt (gap_pos hrt)
    rw [poleTerm_off_val hp11 r t n hrt (poleTerm_off_active hrt hterm)]
    simp only [hrt, false_or, scale]
    rw [padicValNat_dvd_iff_le (p := p) (a := n+1) (by omega),
      padicValNat_dvd_iff_le (p := p) (a := gap r t) hd]
    omega

/-- The selected principal contribution is a rational number, not an
element of F_p. If no positive-depth pole exists it is zero. -/
def deepTerm (p K r t n : ℕ) : ℚ :=
  if 0 < depth p K ∧ scale p K ∣ n+1 ∧
      (r = t ∨ scale p K ∣ gap r t) then poleTerm r t n else 0

theorem deepTerm_eq_filter {p K r t n : ℕ}
    (hp : Nat.Prime p) (hp11 : 11 ≤ p) (hr : r ≤ K) (ht : t ≤ K)
    (hn : n < K) :
    deepTerm p K r t n =
      if 0 < depth p K ∧ poleTerm r t n ≠ 0 ∧
        padicValRat p (poleTerm r t n) = -(7 * (depth p K : ℤ))
      then poleTerm r t n else 0 := by
  by_cases h0 : poleTerm r t n = 0
  · simp [deepTerm, h0]
  · simp [deepTerm, h0, poleTerm_at_depth_iff hp hp11 hr ht hn h0]

theorem deepTerm_nonzero_val {p K r t n : ℕ}
    (hp : Nat.Prime p) (hp11 : 11 ≤ p) (hr : r ≤ K) (ht : t ≤ K)
    (hn : n < K) (hterm : deepTerm p K r t n ≠ 0) :
    padicValRat p (deepTerm p K r t n) = -(7 * (depth p K : ℤ)) := by
  by_cases h : 0 < depth p K ∧ scale p K ∣ n+1 ∧
      (r = t ∨ scale p K ∣ gap r t)
  · have hraw : poleTerm r t n ≠ 0 := by
      simpa [deepTerm, h] using hterm
    simpa [deepTerm, h] using
      (poleTerm_at_depth_iff hp hp11 hr ht hn hraw).2 h.2
  · simp [deepTerm, h] at hterm

theorem omittedTerm_val_gt {p K r t n : ℕ}
    (hp : Nat.Prime p) (hp11 : 11 ≤ p) (hr : r ≤ K) (ht : t ≤ K)
    (hn : n < K) (ha : 0 < depth p K)
    (hraw : poleTerm r t n ≠ 0) (hdeep : deepTerm p K r t n = 0) :
    -(7 * (depth p K : ℤ)) < padicValRat p (poleTerm r t n) := by
  have hge := poleTerm_val_ge hp hp11 hr ht hn hraw
  have hne : padicValRat p (poleTerm r t n) ≠ -(7 * (depth p K : ℤ)) := by
    intro heq
    have hc := (poleTerm_at_depth_iff hp hp11 hr ht hn hraw).1 heq
    have h : 0 < depth p K ∧ scale p K ∣ n+1 ∧
        (r = t ∨ scale p K ∣ gap r t) := ⟨ha, hc⟩
    exact hraw (by simpa [deepTerm, h] using hdeep)
  omega

/-- A finite sum of zero or valuation-bounded terms is zero or retains
the lower valuation bound. Zero is treated separately from its Lean
padicValRat convention. -/
theorem sum_val_ge_or_zero {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (L : ℤ) :
    (∀ i ∈ s, f i = 0 ∨ L ≤ padicValRat p (f i)) →
    (∑ i ∈ s, f i) = 0 ∨ L ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert i s hi ih =>
      intro h
      rw [Finset.sum_insert hi]
      have hrest := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      rcases h i (Finset.mem_insert_self i s) with hz | hv
      · simpa [hz] using hrest
      · rcases hrest with hz | hvs
        · simp [hz, hv]
        · by_cases hsum : f i + (∑ j ∈ s, f j) = 0
          · exact Or.inl hsum
          · exact Or.inr ((le_min hv hvs).trans (padicValRat.min_le_padicValRat_add hsum))

def deepSum (p K r t : ℕ) : ℚ :=
  ∑ n ∈ Finset.range K, deepTerm p K r t n

def remainder (p K r t : ℕ) : ℚ :=
  ∑ n ∈ Finset.range K, (poleTerm r t n - deepTerm p K r t n)

theorem source_deep_split (p K r t : ℕ) (hr : r ≤ K) (ht : t ≤ K) :
    rationalEntry 0 r t = deepSum p K r t + remainder p K r t := by
  rw [← sum_poleTerm K r t hr ht]
  unfold deepSum remainder
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem remainder_high {p K r t : ℕ} (hp : Nat.Prime p) (hp11 : 11 ≤ p)
    (hr : r ≤ K) (ht : t ≤ K) (ha : 0 < depth p K) :
    remainder p K r t = 0 ∨
      -(7 * (depth p K : ℤ)) + 1 ≤ padicValRat p (remainder p K r t) := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold remainder
  apply sum_val_ge_or_zero
  intro n hn
  have hnK := Finset.mem_range.mp hn
  by_cases hc : 0 < depth p K ∧ scale p K ∣ n+1 ∧
      (r = t ∨ scale p K ∣ gap r t)
  · left
    simp [deepTerm, hc]
  · have hz : deepTerm p K r t n = 0 := by simp [deepTerm, hc]
    by_cases hraw : poleTerm r t n = 0
    · left
      simp [hz, hraw]
    · right
      rw [hz, sub_zero]
      have hgt := omittedTerm_val_gt hp hp11 hr ht hnK ha hraw hz
      omega

end NumberTheory.FrontdoorSpecialisation1.WX01
