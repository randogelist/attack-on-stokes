import Mathlib

/-!
The section 5 sumset argument works in any finite abelian group.
An injection into a square gives an integral size estimate at each step.
The two halves of the schedule are then large enough to intersect
after translation and reflection.
-/
namespace CollatzDeltaOne.Positive.Single.Steering

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- For each group element fix one difference witness. Adding the same
element of T to the two entries preserves the difference. -/
theorem growth_step (C T U : Finset G)
    (hC : ∀ x : G, ∃ a ∈ C, ∃ b ∈ C, a - b = x)
    (hU : ∀ a ∈ C, ∀ t ∈ T, a + t ∈ U) :
    Fintype.card G * T.card ≤ U.card ^ 2 := by
  have hw (x : G) : ∃ p : G × G, p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 - p.2 = x := by
    obtain ⟨a, ha, b, hb, he⟩ := hC x
    exact ⟨(a,b), ha, hb, he⟩
  choose p hp using hw
  let F : G × G → G × G := fun v => ((p v.1).1 + v.2, (p v.1).2 + v.2)
  have recover (v : G × G) : (F v).1 - (F v).2 = v.1 := by
    change (p v.1).1 + v.2 - ((p v.1).2 + v.2) = v.1
    rw [add_sub_add_right_eq_sub, (hp v.1).2.2]
  have hinj : Function.Injective F := by
    intro v w he
    have hx : v.1 = w.1 := (recover v).symm.trans
      ((congrArg (fun u : G × G => u.1 - u.2) he).trans (recover w))
    have ht : (p v.1).1 + v.2 = (p w.1).1 + w.2 := congrArg Prod.fst he
    rw [hx] at ht
    exact Prod.ext hx (add_left_cancel ht)
  have hcard : ((univ : Finset G) ×ˢ T).card ≤ (U ×ˢ U).card := by
    refine card_le_card_of_injOn F ?_ hinj.injOn
    intro v hv
    have ht := (mem_product.mp (show v ∈ (univ : Finset G) ×ˢ T from hv)).2
    exact mem_product.mpr ⟨hU _ (hp v.1).1 _ ht, hU _ (hp v.1).2.1 _ ht⟩
  simpa only [card_product, card_univ, sq] using hcard

private noncomputable def attainable (C : ℕ → Finset G) (n : ℕ) : Finset G := by
  classical
  exact univ.filter fun z =>
    ∃ f : ℕ → G, (∀ i < n, f i ∈ C i) ∧ (∑ i ∈ range n, f i) = z

private theorem mem_attainable {C : ℕ → Finset G} {n : ℕ} {z : G} :
    z ∈ attainable C n ↔
      ∃ f : ℕ → G, (∀ i < n, f i ∈ C i) ∧ (∑ i ∈ range n, f i) = z := by
  classical
  simp only [attainable, mem_filter, mem_univ, true_and]

private theorem extend_sum (C : ℕ → Finset G) (n : ℕ)
    (a : G) (ha : a ∈ C n) (t : G) (ht : t ∈ attainable C n) :
    a + t ∈ attainable C (n+1) := by
  obtain ⟨f, hf, he⟩ := mem_attainable.mp ht
  let g : ℕ → G := fun i => if i < n then f i else a
  refine mem_attainable.mpr ⟨g, ?_, ?_⟩
  · intro i hi
    by_cases h : i < n
    · simpa only [g, if_pos h] using hf i h
    · have hie : i = n := by omega
      subst i
      simpa only [g, if_neg (lt_irrefl n)] using ha
  · have hs : (∑ i ∈ range n, g i) = ∑ i ∈ range n, f i :=
      sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
    rw [sum_range_succ, hs, he, show g n = a from if_neg (lt_irrefl n), add_comm]

private theorem power_step (D T U k : ℕ) (h : D^k ≤ D * T^k) (hu : D*T ≤ U^2) :
    D^(k*2) ≤ D * U^(k*2) := by
  calc
    _ = D^k * D^k := by rw [pow_mul, sq]
    _ ≤ D^k * (D * T^k) := Nat.mul_le_mul_left _ h
    _ = D * (D * T)^k := by rw [mul_pow, Nat.mul_left_comm (D^k) D (T^k)]
    _ ≤ D * (U^2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    _ = D * U^(k*2) := by rw [← pow_mul, Nat.mul_comm 2 k]

private theorem growth_iter (C : ℕ → Finset G) (n : ℕ)
    (hC : ∀ i < n, ∀ x : G, ∃ a ∈ C i, ∃ b ∈ C i, a - b = x) :
    (Fintype.card G)^(2^n : ℕ) ≤ Fintype.card G * (attainable C n).card^(2^n : ℕ) := by
  induction n with
  | zero =>
    have hz : (0 : G) ∈ attainable C 0 := by
      exact mem_attainable.mpr ⟨fun _ => 0, by simp, by simp⟩
    have hp : 1 ≤ (attainable C 0).card := card_pos.mpr ⟨0,hz⟩
    simpa only [pow_zero, pow_one, mul_one] using Nat.mul_le_mul_left (Fintype.card G) hp
  | succ n ih =>
    have hu := growth_step (C n) (attainable C n) (attainable C (n+1))
      (hC n (Nat.lt_succ_self n)) (extend_sum C n)
    rw [pow_succ (2 : ℕ) n]
    exact power_step _ _ _ _ (ih (fun i hi => hC i (Nat.lt_succ_of_lt hi))) hu

private theorem strict_half (D T k : ℕ) (hD : 0 < D) (hs : D < 2^k)
    (h : D^k ≤ D * T^k) : D < 2*T := by
  have ht : 0 < T^k := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at h
    exact (not_le_of_gt (pow_pos hD k)) h
  by_contra! hsmall
  have hp := Nat.pow_le_pow_left hsmall k
  rw [mul_pow] at hp
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hs ht)) (hp.trans h)

private theorem add_cover (A B : Finset G)
    (ha : Fintype.card G < 2*A.card) (hb : Fintype.card G < 2*B.card) (z : G) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  let f : G → G := fun b => z - b
  have hi : Function.Injective f := by
    intro a b h
    change z - a = z - b at h
    exact sub_right_inj.mp h
  by_contra! h
  have hd : Disjoint A (B.image f) := by
    refine disjoint_left.mpr ?_
    intro a h₁ h₂
    obtain ⟨b, hb', he⟩ := mem_image.mp h₂
    have he' : a = z - b := he.symm
    exact h a h₁ b hb' (eq_sub_iff_add_eq.mp he')
  have hc := card_le_univ (A ∪ B.image f)
  rw [card_union_of_disjoint hd, card_image_of_injective B hi] at hc
  omega

/-- Two blocks of n difference bases suffice under the displayed
size inequality. All manipulations of the exponent are symbolic. -/
theorem growth_two (C : ℕ → Finset G) (n : ℕ)
    (hC : ∀ i < n+n, ∀ x : G, ∃ a ∈ C i, ∃ b ∈ C i, a - b = x)
    (hG : Fintype.card G < 2 ^ (2 ^ n : ℕ)) (z : G) :
    ∃ f : ℕ → G, (∀ i < n+n, f i ∈ C i) ∧ (∑ i ∈ range (n+n), f i) = z := by
  let B : ℕ → Finset G := fun i => C (n+i)
  have ha := growth_iter C n (fun i hi => hC i (by omega))
  have hb := growth_iter B n (fun i hi => hC (n+i) (by omega))
  have hp : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨a, ha', b, hb', hab⟩ := add_cover (attainable C n) (attainable B n)
    (strict_half _ _ _ hp hG ha) (strict_half _ _ _ hp hG hb) z
  obtain ⟨f, hf, hfa⟩ := mem_attainable.mp ha'
  obtain ⟨g, hg, hgb⟩ := mem_attainable.mp hb'
  let w : ℕ → G := fun i => if i < n then f i else g (i-n)
  refine ⟨w, ?_, ?_⟩
  · intro i hi
    by_cases h : i < n
    · simpa only [w, if_pos h] using hf i h
    · have hm : g (i-n) ∈ C (n+(i-n)) := hg (i-n) (by omega)
      rw [show n+(i-n) = i by omega] at hm
      simpa only [w, if_neg h] using hm
  · have h₁ : (∑ i ∈ range n, w i) = ∑ i ∈ range n, f i :=
      sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
    have h₂ : (∑ i ∈ range n, w (n+i)) = ∑ i ∈ range n, g i := by
      refine sum_congr rfl ?_
      intro i _
      unfold w
      rw [if_neg (by omega : ¬ n+i < n), show n+i-n = i by omega]
    rw [sum_range_add, h₁, h₂, hfa, hgb, hab]

theorem growth (C : ℕ → Finset G)
    (hC : ∀ i < 100, ∀ x : G, ∃ a ∈ C i, ∃ b ∈ C i, a - b = x)
    (hG : Fintype.card G < 2 ^ (2 ^ 50 : ℕ)) (z : G) :
    ∃ f : ℕ → G, (∀ i < 100, f i ∈ C i) ∧ (∑ i ∈ range 100, f i) = z :=
  growth_two C 50 hC hG z

open scoped Pointwise in
theorem growth_sub (C : ℕ → Finset G)
    (hC : ∀ i < 100, C i - C i = univ)
    (hG : Fintype.card G < 2 ^ (2 ^ 50 : ℕ)) (z : G) :
    ∃ f : ℕ → G, (∀ i < 100, f i ∈ C i) ∧ (∑ i ∈ range 100, f i) = z := by
  refine growth C ?_ hG z
  intro i hi x
  apply Finset.mem_sub.mp
  rw [hC i hi]
  exact mem_univ x

end CollatzDeltaOne.Positive.Single.Steering
