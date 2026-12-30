import CollatzUniformPrefixBound.Spine.Paths

/-!
Pack centered successors in four nested intervals of lengths one to
four times the minimum spacing. Each interval bounds one increment
of the weight. The cost of the resulting branches then factors over
the independent bit pairs after the first pair.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def weight (D x : ℤ) : ℝ :=
  if 10000 * |x| < 1249 * D then 1
  else if 10000 * |x| < 2498 * D then 925/1000
  else if 10000 * |x| < 3747 * D then 71/100
  else if 10000 * |x| < 4996 * D then 39/100
  else 1/100

theorem weight_nonneg (D x : ℤ) : 0 ≤ weight D x := by
  unfold weight
  split_ifs <;> norm_num

private theorem packed {D : ℤ} (S : Finset ℤ) (b : ℤ → ℤ)
    (hs : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → 2498 * D ≤ 10000 * |b a - b a'|)
    (L U : ℤ) (hr : ∀ a ∈ S, L ≤ 10000 * b a ∧ 10000 * b a < U)
    (n : ℕ) (hw : U ≤ L + (n : ℤ) * (2498 * D)) : S.card ≤ n := by
  induction n generalizing S L with
  | zero =>
    by_contra hn
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨hl, hu⟩ := hr a ha
    norm_num at hw
    omega
  | succ n ih =>
    by_cases h : S.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S b h
      have hs' : ∀ x ∈ S.erase a, ∀ y ∈ S.erase a, x ≠ y →
          2498 * D ≤ 10000 * |b x - b y| := by
        intro x hx y hy
        exact hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      have hr' : ∀ x ∈ S.erase a,
          L + 2498 * D ≤ 10000 * b x ∧ 10000 * b x < U := by
        intro x hx
        obtain ⟨hne, hx'⟩ := mem_erase.mp hx
        have hd := hs x hx' a ha hne
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin x hx'))] at hd
        have hl := (hr a ha).1
        exact ⟨by omega, (hr x hx').2⟩
      have hw' : U ≤ L + 2498 * D + (n : ℤ) * (2498 * D) := by
        rw [Nat.cast_succ, add_mul, one_mul] at hw
        omega
      have hh := ih (S := S.erase a) (L := L + 2498 * D) hs' hr' hw'
      rw [card_erase_of_mem ha] at hh
      omega
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _

private def layer (D k x : ℤ) : ℝ := if 10000 * |x| < k * D then 1 else 0

private theorem weight_eq {D : ℤ} (hD : 0 < D) (x : ℤ) :
    weight D x = 1/100 + (38/100) * layer D 4996 x + (32/100) * layer D 3747 x +
      (215/1000) * layer D 2498 x + (75/1000) * layer D 1249 x := by
  unfold weight layer
  split_ifs <;> norm_num <;> omega

theorem fan_bound {D : ℤ} (hD : 0 < D) (S : Finset ℤ) (b : ℤ → ℤ)
    (hc : ∀ a ∈ S, 2 * |b a| ≤ D)
    (hs : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → 2498 * D ≤ 10000 * |b a - b a'|) :
    S.card ≤ 5 ∧ (∑ a ∈ S, weight D (b a)) ≤ 607/200 := by
  have hc5 : S.card ≤ 5 := by
    refine packed S b hs (-(5000 * D)) (5001 * D) ?_ 5 ?_
    · intro a ha
      have h := hc a ha
      have hl := neg_abs_le (b a)
      have hu := le_abs_self (b a)
      constructor <;> omega
    · norm_num
      omega
  have bound (k : ℤ) (n : ℕ) (hk : 2 * k = (n : ℤ) * 2498) :
      (∑ a ∈ S, layer D k (b a)) ≤ (n : ℝ) := by
    have hcard : (S.filter fun a => 10000 * |b a| < k * D).card ≤ n := by
      refine packed _ b (D := D) ?_ (-(k * D)) (k * D) ?_ n ?_
      · intro x hx y hy
        exact hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      · intro x hx
        have hm := (mem_filter.mp hx).2
        have hl := neg_abs_le (b x)
        have hu := le_abs_self (b x)
        constructor <;> omega
      · rw [← mul_assoc, ← hk]
        linarith
    unfold layer
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  refine ⟨hc5, ?_⟩
  have h1 := bound 1249 1 (by norm_num)
  have h2 := bound 2498 2 (by norm_num)
  have h3 := bound 3747 3 (by norm_num)
  have h4 := bound 4996 4 (by norm_num)
  have h5 : (S.card : ℝ) ≤ 5 := by exact_mod_cast hc5
  norm_num at h1 h2 h3 h4
  simp only [weight_eq hD, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith only [h1, h2, h3, h4, h5]

def cost (c : ℕ) : ℝ := if c = 1 then 607/200 else 4

private theorem prefix_sum {g d : ℕ} (h : g ≤ d) :
    (∑ w : Word (2*d), ∏ k ∈ range g, cost (pc w k)) =
      (4 : ℝ)^d * (1407/400)^g := by
  induction g generalizing d with
  | zero =>
    norm_num [Word, Fintype.card_fun, pow_mul]
  | succ g ih =>
    cases d with
    | zero => omega
    | succ d =>
      calc
        _ = (1407/100 : ℝ) * (∑ w : Word (2*d), ∏ k ∈ range g, cost (pc w k)) := by
          rw [Nat.mul_succ 2 d]
          refine (sum_pairs (2*d) (fun w : Word (2*d+2) =>
            ∏ k ∈ range (g+1), cost (pc w k))).trans ?_
          rw [mul_sum]
          refine sum_congr rfl ?_
          intro w _
          simp only [prod_range_succ', pc_head, pc_tail, Bool.toNat_false, Bool.toNat_true,
            Nat.zero_add, Nat.add_zero, show (1 : ℕ) + 1 = 2 by rfl,
            show cost 0 = 4 by norm_num [cost],
            show cost 1 = 607/200 by norm_num [cost],
            show cost 2 = 4 by norm_num [cost]]
          ring
        _ = _ := by
          rw [ih (show g ≤ d by omega), pow_succ, pow_succ]
          ring

theorem suffix_sum {g d : ℕ} (h : g+1 ≤ d) :
    (∑ w : Word (2*d), ∏ k ∈ range g, cost (pc w (k+1))) =
      (4 : ℝ)^d * (1407/400)^g := by
  cases d with
  | zero => omega
  | succ d =>
    calc
      _ = 4 * (∑ w : Word (2*d), ∏ k ∈ range g, cost (pc w k)) := by
        rw [Nat.mul_succ 2 d]
        refine (sum_pairs (2*d) (fun w : Word (2*d+2) =>
          ∏ k ∈ range g, cost (pc w (k+1)))).trans ?_
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro w _
        simp only [pc_tail]
        ring
      _ = _ := by
        rw [prefix_sum (show g ≤ d by omega), pow_succ]
        ring

end CollatzDeltaOne.Positive.TowardOne.Fan
end
