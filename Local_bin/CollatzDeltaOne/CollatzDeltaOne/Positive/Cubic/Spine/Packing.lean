import Mathlib

/-!
For a fixed residue, measure each point in units of the period from the
least point of the fiber. Its index is then bounded by the scaled span.
-/
namespace CollatzDeltaOne.Positive.Cubic
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem packing_card {α : Type} (t : Finset α) (x : α → ℕ)
    (d z m M : ℕ) (hinj : Set.InjOn x (↑t : Set α))
    (hres : ∀ a ∈ t, x a % d = z)
    (hspan : ∀ a ∈ t, ∀ b ∈ t, m * x a ≤ m * x b + M) :
    t.card * (m * d) ≤ M + m * d := by
  classical
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ht]
  obtain ⟨u, hu, hmin⟩ := t.exists_min_image (fun a => x a / d) ht
  let k (a : α) := x a / d - x u / d
  have hx (a : α) (ha : a ∈ t) : x a = x u + d * k a := by
    have he : x u / d + k a = x a / d := by
      have hu' : x u / d ≤ x a / d := hmin a ha
      unfold k
      omega
    calc
      x a = z + d * (x a / d) := by rw [← hres a ha, Nat.mod_add_div]
      _ = z + d * (x u / d) + d * k a := by
        rw [add_assoc, ← Nat.mul_add, he]
      _ = x u + d * k a := by rw [← hres u hu, Nat.mod_add_div]
  have hi : Set.InjOn k (↑t : Set α) := by
    intro a ha b hb he
    apply hinj ha hb
    rw [hx a ha, hx b hb, he]
  obtain ⟨v, hv, hmax⟩ := t.exists_max_image k ht
  have hsub : t.image k ⊆ range (k v + 1) := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hmax a ha))
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi, card_range] at hc
  have hb := hspan v hv u hu
  rw [hx v hv, Nat.mul_add] at hb
  calc
    _ ≤ (k v + 1) * (m * d) := Nat.mul_le_mul_right _ hc
    _ = m * (d * k v) + m * d := by ring
    _ ≤ M + m * d := Nat.add_le_add (Nat.le_of_add_le_add_left hb) le_rfl

theorem packing {α : Type} (s : Finset α) (x : α → ℕ) (n h q : ℕ)
    (hinj : Set.InjOn x (↑s : Set α))
    (hspan : ∀ a ∈ s, ∀ b ∈ s, 3^h * x a ≤ 3^h * x b + (8 * 3^32) * 2^n)
    (hd : 3^(h+q) ≤ 3^32 * 2^n) (f : ℕ → ℝ) :
    (∑ a ∈ s, (3:ℝ)^h / 2^n * |f (x a % 3^q)|) ≤
      9 * 3^32 * ((∑ z ∈ Finset.range (3^q), |f z|) / (3:ℝ)^q) := by
  let F (z : ℕ) := s.filter (fun a => x a % 3^q = z)
  have hc (z : ℕ) :
      ((F z).card : ℝ) * ((3 : ℝ)^h / 2^n) ≤ 9 * 3^32 / (3 : ℝ)^q := by
    have hs (a : α) (ha : a ∈ F z) : a ∈ s := (mem_filter.mp ha).1
    have hb := packing_card (F z) x (3^q) z (3^h) ((8 * 3^32) * 2^n)
      (by intro a ha b hb he; exact hinj (hs a ha) (hs b hb) he)
      (fun a ha => (mem_filter.mp ha).2)
      (fun a ha b hb => hspan a (hs a ha) b (hs b hb))
    have hn : (F z).card * (3^h * 3^q) ≤ 9 * 3^32 * 2^n := by
      rw [pow_add] at hd
      calc
        _ ≤ (8 * 3^32) * 2^n + 3^h * 3^q := hb
        _ ≤ (8 * 3^32) * 2^n + 3^32 * 2^n := Nat.add_le_add le_rfl hd
        _ = _ := by rw [← Nat.add_mul, ← Nat.succ_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      mul_assoc ((F z).card : ℝ)]
    exact_mod_cast hn
  calc
    _ = ∑ z ∈ range (3^q), ∑ _a ∈ F z, (3 : ℝ)^h / 2^n * |f z| := by
      unfold F
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro a _
      rw [sum_eq_single (x a % 3^q)]
      · simp
      · intro z _ hne
        exact if_neg (Ne.symm hne)
      · intro hnot
        exact False.elim (hnot (mem_range.mpr (Nat.mod_lt _ (by positivity))))
    _ ≤ ∑ z ∈ range (3^q), (9 * 3^32 / (3 : ℝ)^q) * |f z| := by
      refine sum_le_sum ?_
      intro z _
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc z) (abs_nonneg _)
    _ = _ := by rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]

end CollatzDeltaOne.Positive.Cubic
