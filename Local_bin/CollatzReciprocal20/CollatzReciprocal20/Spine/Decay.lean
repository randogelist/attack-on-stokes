import Mathlib

/-!
Finite estimates for BXM (28) and (29).  The residue bound does not
discard high values of the numerator. The scan and descent lemmas are
generic and leave the concrete phase and frequency estimates explicit.
-/

set_option maxHeartbeats 1500000

namespace CollatzRS20
open Finset

/-- At the largest value in a fibre, every smaller value consumes one
distinct quotient slot, so the sum of the values pays for all pairs. -/
private theorem bxm_one_fibre {α : Type*} (s : Finset α) (Y : α → ℕ)
    (D x : ℕ) (hinj : Set.InjOn Y (↑s : Set α))
    (hres : ∀ a ∈ s, Y a % D = x) :
    D * s.card ^ 2 ≤ D * s.card + 2 * ∑ a ∈ s, Y a := by
  classical
  revert hinj hres
  refine Finset.induction_on_max_value Y (motive := fun v =>
    Set.InjOn Y (↑v : Set α) → (∀ a ∈ v, Y a % D = x) →
      D * v.card ^ 2 ≤ D * v.card + 2 * ∑ a ∈ v, Y a) s ?_ ?_
  · simp
  · intro a s ha hmax ih
    intro hinj hres
    have hmem {b : α} (hb : b ∈ s) : b ∈ insert a s := mem_insert_of_mem hb
    have hat : a ∈ insert a s := mem_insert_self _ _
    have hi : Set.InjOn Y (↑s : Set α) := by
      intro b hb c hc he
      exact hinj (hmem hb) (hmem hc) he
    have hr : ∀ b ∈ s, Y b % D = x := fun b hb => hres b (hmem hb)
    have hslot : s.card ≤ (range (Y a / D)).card := by
      refine Finset.card_le_card_of_injOn (fun b => Y b / D) ?_ ?_
      · intro b hb
        change Y b / D ∈ range (Y a / D)
        apply mem_range.mpr
        exact lt_of_le_of_ne (Nat.div_le_div_right (hmax b hb)) (by
          intro hq
          have he : Y b = Y a := by
            calc
              _ = Y b % D + D * (Y b / D) := (Nat.mod_add_div _ _).symm
              _ = Y a % D + D * (Y a / D) := by rw [hr b hb, hres a hat, hq]
              _ = _ := Nat.mod_add_div _ _
          exact ha ((hinj (hmem hb) hat he) ▸ (show b ∈ s from hb)))
      · intro b hb c hc hq
        change Y b / D = Y c / D at hq
        apply hi hb hc
        calc
          _ = Y b % D + D * (Y b / D) := (Nat.mod_add_div _ _).symm
          _ = Y c % D + D * (Y c / D) := by rw [hr b hb, hr c hc, hq]
          _ = _ := Nat.mod_add_div _ _
    rw [card_range] at hslot
    have hy : D * s.card ≤ Y a :=
      (Nat.mul_le_mul_left D hslot).trans (Nat.mul_div_le _ _)
    rw [card_insert_of_notMem ha, sum_insert ha]
    calc
      _ = D * s.card ^ 2 + 2 * (D * s.card) + D := by ring
      _ ≤ (D * s.card + 2 * ∑ b ∈ s, Y b) + 2 * Y a + D :=
        Nat.add_le_add (Nat.add_le_add (ih hi hr) (Nat.mul_le_mul_left 2 hy)) le_rfl
      _ = _ := by ring

/-- First moment controls the entire square sum after reduction modulo D.
This estimate uses no tail bound on the integer representatives. -/
theorem bxm_residue_energy {α : Type*} (s : Finset α) (Y : α → ℕ)
    (D : ℕ) (hD : 0 < D) (hinj : Set.InjOn Y (↑s : Set α)) :
    D * (∑ x ∈ range D, ((s.filter (fun a => Y a % D = x)).card)^2) ≤
      D * s.card + 2 * ∑ a ∈ s, Y a := by
  have hm : ∀ a ∈ s, Y a % D ∈ range D :=
    fun a _ => mem_range.mpr (Nat.mod_lt (Y a) hD)
  have htotal := sum_fiberwise_of_maps_to (s := s) (t := range D)
    (g := fun a => Y a % D) hm Y
  have hcard : (∑ x ∈ range D, (s.filter (fun a => Y a % D = x)).card) = s.card := by
    simpa using sum_fiberwise_of_maps_to (s := s) (t := range D)
      (g := fun a => Y a % D) hm (fun _ => (1 : ℕ))
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ range D, (D * (s.filter (fun a => Y a % D = x)).card +
        2 * ∑ a ∈ s.filter (fun a => Y a % D = x), Y a) := by
      refine sum_le_sum ?_
      intro x _
      apply bxm_one_fibre _ Y D x
      · intro a ha b hb he
        exact hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
      · exact fun a ha => (mem_filter.mp ha).2
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hcard, htotal]

section Scan
variable {α β : Type*} [Fintype β]

/-- Starting with a target of m hits, scan n symbols. The indicator or
count at a state is fixed before the symbol of the current step is read.
Weights may include both the symbol probability and a contraction. -/
noncomputable def bxmScan (step : α → β → α) (w : α → β → ℝ)
    (hits : α → ℕ) (pay : ℕ → ℝ) : ℕ → ℕ → α → ℝ
  | 0, m, _ => pay m
  | n+1, m, x =>
    ∑ y : β, w x y * bxmScan step w hits pay n (m - hits x) (step x y)

/-- A finite predictable scan costs at most θ^m plus the unweighted
probability of fewer than m hits. No auxiliary random bits are needed. -/
theorem bxm_scan_bound (step : α → β → α) (w p : α → β → ℝ)
    (hits : α → ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hw : ∀ x y, 0 ≤ w x y) (hp : ∀ x y, w x y ≤ p x y)
    (hcontract : ∀ x, (∑ y : β, w x y) ≤ θ ^ hits x)
    (n m : ℕ) (x : α) :
    bxmScan step w hits (fun _ => 1) n m x ≤ θ ^ m +
      bxmScan step p hits (fun k => if k = 0 then 0 else 1) n m x := by
  let miss : ℕ → ℝ := fun k => if k = 0 then 0 else 1
  have hnon (k l : ℕ) (z : α) : 0 ≤ bxmScan step p hits miss k l z := by
    induction k generalizing l z with
    | zero => simp only [bxmScan, miss]; split <;> norm_num
    | succ k ih =>
      rw [bxmScan]
      exact sum_nonneg (fun y _ => mul_nonneg ((hw z y).trans (hp z y)) (ih _ _))
  change bxmScan step w hits (fun _ => 1) n m x ≤ θ ^ m + bxmScan step p hits miss n m x
  induction n generalizing m x with
  | zero =>
    by_cases h : m = 0
    · simp [bxmScan, miss, h]
    · simp only [bxmScan, miss, if_neg h]
      exact le_add_of_nonneg_left (pow_nonneg hθ _)
  | succ n ih =>
    have hscale : (∑ y : β, w x y * θ ^ (m - hits x)) ≤ θ ^ m := by
      rw [← sum_mul]
      calc
        _ ≤ θ ^ hits x * θ ^ (m - hits x) :=
          mul_le_mul_of_nonneg_right (hcontract x) (pow_nonneg hθ _)
        _ ≤ _ := by
          rw [← pow_add]
          exact pow_le_pow_of_le_one hθ hθ' (by omega)
    simp only [bxmScan]
    refine le_trans ?_ (add_le_add hscale le_rfl)
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro y _
    have h := mul_le_mul_of_nonneg_left (ih (m - hits x) (step x y)) (hw x y)
    rw [mul_add] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hp x y) (hnon _ _ _)))

end Scan

/-- The state i can include the remaining length and primitive frequency.
Only the factor-of-twenty bound on the selected smaller rank is used. -/
theorem bxm_polynomial_decay {ι : Type*} (F : ℕ → ι → ℝ)
    (N R : ℕ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ r i, 0 ≤ F r i)
    (hbase : ∀ r ≤ R, ∀ i, F r i ≤ 1)
    (hstep : ∀ r > R, ∀ i, ∃ s < r, r ≤ 20 * s ∧ ∃ j,
      F r i ≤ F s j / (2 * (20 : ℝ)^N) + B / (r : ℝ)^N)
    (r : ℕ) (i : ι) :
    (r : ℝ)^N * F r i ≤ (R : ℝ)^N + 2 * B := by
  induction r using Nat.strong_induction_on generalizing i with
  | h r ih =>
    by_cases hr : r ≤ R
    · calc
        _ ≤ (r : ℝ)^N * 1 := mul_le_mul_of_nonneg_left (hbase r hr i) (by positivity)
        _ ≤ (R : ℝ)^N := by
          rw [mul_one]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    obtain ⟨s, hsr, hs, j, hj⟩ := hstep r (by omega) i
    have hr0 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hpow : (r : ℝ)^N ≤ (20 : ℝ)^N * (s : ℝ)^N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) _
    have hmain : (r : ℝ)^N * (F s j / (2 * (20 : ℝ)^N)) ≤
        ((R : ℝ)^N + 2 * B) / 2 := by
      calc
        _ ≤ ((20 : ℝ)^N * (s : ℝ)^N) * (F s j / (2 * (20 : ℝ)^N)) :=
          mul_le_mul_of_nonneg_right hpow (div_nonneg (hF s j) (by positivity))
        _ = ((s : ℝ)^N * F s j) / 2 := by field_simp <;> ring
        _ ≤ _ := div_le_div_of_nonneg_right (ih s hsr j) (by norm_num)
    have htail : (r : ℝ)^N * (B / (r : ℝ)^N) = B := by field_simp <;> ring
    have hh := mul_le_mul_of_nonneg_left hj (pow_nonneg hr0.le N)
    rw [mul_add, htail] at hh
    linarith only [hh, hmain, show 0 ≤ (R : ℝ)^N by positivity]

end CollatzRS20
