import Mathlib

/-!
Use binomial moments directly. Slots use disjoint descending windows,
so one differing entry can be isolated by a product of linear factors.
All counting inequalities are symbolic in the large parameters.
-/
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000

def binMoment {p : ℕ} (a : Fin p → ℕ) (h : ℕ) : ℕ :=
  ∑ i, 3^i.val * (a i).choose h

private theorem geom_lt (p : ℕ) : (∑ i : Fin p, (3:ℕ)^i.val) < 3^p := by
  rw [← sum_range (n := p) (fun i => (3:ℕ)^i)]
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, pow_succ]; omega

theorem binMoment_lt {p N : ℕ} {a : Fin p → ℕ} (ha : ∀ i, a i ≤ 3^N) (h : ℕ) :
    binMoment a h < 3^(p+N*h) := by
  rw [pow_add,pow_mul]
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right (geom_lt p)
    (show 0 < ((3:ℕ)^N)^h by positivity))
  rw [sum_mul]
  exact sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (ha i) _))

private def term (S : Finset ℕ) (n k : ℕ) : ℤ :=
  (∏ x ∈ S, ((n:ℤ)-x)) * (n.choose k : ℤ)

private theorem next_term {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) (n k : ℕ) :
    term (insert x S) n k =
      ((k:ℤ)-x) * term S n k + ((k:ℤ)+1) * term S n (k+1) := by
  have hh := Nat.add_one_mul_choose_eq n k
  rw [Nat.choose_succ_succ'] at hh
  have hi : ((n:ℤ)+1) * (n.choose k : ℤ) =
      ((n.choose k : ℤ) + (n.choose (k+1) : ℤ)) * ((k:ℤ)+1) := by exact_mod_cast hh
  unfold term
  rw [prod_insert hx]
  linear_combination (∏ y ∈ S, ((n:ℤ)-y)) * hi

private def tested {p : ℕ} (a : Fin p → ℕ) (S : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ i, (3:ℤ)^i.val * term S (a i) k

private theorem tested_insert {S : Finset ℕ} {x p : ℕ} (hx : x ∉ S)
    (a : Fin p → ℕ) (k : ℕ) :
    tested a (insert x S) k =
      ((k:ℤ)-x)*tested a S k + ((k:ℤ)+1)*tested a S (k+1) := by
  unfold tested
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [next_term hx]
  ring

private theorem tested_eq {p : ℕ} {a b : Fin p → ℕ}
    (h : ∀ k < p+p, binMoment a k = binMoment b k) (S : Finset ℕ) :
    ∀ k, S.card+k < p+p → tested a S k = tested b S k := by
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [card_empty,zero_add] at hk
    have H := congrArg (fun z : ℕ => (z:ℤ)) (h k hk)
    simpa [binMoment,tested,term] using H
  | @insert x S hx ih =>
    intro k hk
    rw [card_insert_of_notMem hx] at hk
    rw [tested_insert hx,tested_insert hx,ih k (by omega),ih (k+1) (by omega)]

private theorem separation {p : ℕ} {a b : Fin p → ℕ}
    (ha : StrictAnti a) (i : Fin p) (hi : ∀ j, a i ≠ b j) :
    ∃ k < p+p, binMoment a k ≠ binMoment b k := by
  classical
  by_contra! h
  let S := (univ.erase i).image a ∪ univ.image b
  have hl : S.card ≤ (p-1)+p := by
    refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
    · simp
    · simp
  have hip := i.isLt
  have hh := tested_eq h S 0 (by omega)
  have ht (x : ℕ) (hx : x ∈ S) : term S x 0 = 0 := by
    have hz : (∏ y ∈ S, ((x:ℤ)-y)) = 0 :=
      prod_eq_zero hx (sub_self _)
    simp only [term,hz,zero_mul]
  have hb : tested b S 0 = 0 := sum_eq_zero fun j _ => by
    rw [ht _ (mem_union_right _ (mem_image_of_mem b (mem_univ j))),mul_zero]
  have hz : a i ∉ S := by
    intro hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨j,hj,hji⟩ := mem_image.mp hm
      exact (mem_erase.mp hj).1 (ha.injective hji)
    · obtain ⟨j,_,hj⟩ := mem_image.mp hm
      exact hi j hj.symm
  have h₀ : tested a S 0 = (3:ℤ)^i.val * term S (a i) 0 := by
    refine sum_eq_single_of_mem i (mem_univ i) ?_
    intro j hj hji
    rw [ht _ (mem_union_left _ (mem_image_of_mem a (mem_erase.mpr ⟨hji,hj⟩))),mul_zero]
  rw [hb,h₀] at hh
  refine (mul_ne_zero (show (3:ℤ)^i.val ≠ 0 by positivity) ?_) hh
  unfold term
  refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) (by simp)
  intro x hx
  exact sub_ne_zero.mpr (by exact_mod_cast (show a i ≠ x from fun he => hz (he.symm ▸ hx)))

private def slots {p A : ℕ} (u : Fin p → Fin A) (i : Fin p) :=
  (p-1-i.val)*A + (u i).val

private theorem slots_lt {p A : ℕ} (u : Fin p → Fin A) (i : Fin p) :
    slots u i < p*A := by
  have h := i.isLt
  have hh := Nat.mul_le_mul_right A (show p-1-i.val+1 ≤ p by omega)
  rw [Nat.succ_mul] at hh
  unfold slots
  exact (show (p-1-i.val)*A + (u i).val < (p-1-i.val)*A + A by have := (u i).isLt; omega).trans_le hh

private theorem slots_sep {p A : ℕ} (u v : Fin p → Fin A) {i j : Fin p} (h : i < j) :
    slots v j < slots u i := by
  have h' : i.val < j.val := h
  have hj := j.isLt
  have hh := Nat.mul_le_mul_right A (show p-1-j.val+1 ≤ p-1-i.val by omega)
  rw [Nat.succ_mul] at hh
  unfold slots
  have := (v j).isLt
  omega

private theorem first_difference {p A : ℕ} {u v : Fin p → Fin A} (h : u ≠ v) :
    ∃ k < p+p, binMoment (slots u) k ≠ binMoment (slots v) k := by
  have hex : ∃ i, u i ≠ v i := by by_contra! he; exact h (funext he)
  obtain ⟨i,hi⟩ := hex
  apply separation (a := slots u) (b := slots v) (by intro j k hjk; exact slots_sep u u hjk) i
  intro j
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (slots_sep u v hij).ne'
  · subst j
    intro he
    unfold slots at he
    exact hi (Fin.ext (Nat.add_left_cancel he))
  · exact (slots_sep v u hij).ne

private theorem moment_count (p N k : ℕ) :
    Fintype.card (∀ i : Fin k, Fin (3^(p+N*i.val))) = 3^(k*p+N*(k*(k-1)/2)) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,← mul_sum]
  rw [← sum_range (n := k) (fun i => i),sum_range_id]

theorem collision_lists {p U N k : ℕ} (hp : p*3^U ≤ 3^N)
    (hc : k*p+N*(k*(k-1)/2) < U*p) :
    ∃ (a b : Fin p → ℕ) (d : ℕ), StrictAnti a ∧ StrictAnti b ∧
      (∀ i, a i ≤ 3^N) ∧ (∀ i, b i ≤ 3^N) ∧ k ≤ d ∧ d < p+p ∧
      (∀ h < d, binMoment a h = binMoment b h) ∧ binMoment b d < binMoment a d := by
  classical
  have hb (u : Fin p → Fin (3^U)) (i : Fin p) : slots u i ≤ 3^N :=
    (slots_lt u i).le.trans hp
  let f : (Fin p → Fin (3^U)) → (∀ i : Fin k, Fin (3^(p+N*i.val))) :=
    fun u i => ⟨binMoment (slots u) i.val, binMoment_lt (hb u) i.val⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    have h := Fintype.card_le_of_injective f hi
    rw [Fintype.card_pi_const, Fintype.card_fin, ← pow_mul, moment_count] at h
    exact (Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) hc).not_ge h
  have hdup : ∃ u v, f u = f v ∧ u ≠ v := by
    by_contra! h
    exact hn (fun {u v} huv => h u v huv)
  obtain ⟨u,v,he,huv⟩ := hdup
  have heq (i : ℕ) (hi : i < k) : binMoment (slots u) i = binMoment (slots v) i :=
    congrArg Fin.val (congrFun he ⟨i,hi⟩)
  have hex : ∃ d, binMoment (slots u) d ≠ binMoment (slots v) d :=
    (first_difference huv).imp fun _ h => h.2
  let d := Nat.find hex
  have hd : binMoment (slots u) d ≠ binMoment (slots v) d := Nat.find_spec hex
  have hl : k ≤ d := le_of_not_gt fun h => hd (heq d h)
  have hu : d < p+p := by
    obtain ⟨i,hi,hi'⟩ := first_difference huv
    exact (Nat.find_min' hex hi').trans_lt hi
  have hpre (i : ℕ) (hi : i < d) : binMoment (slots u) i = binMoment (slots v) i :=
    not_not.mp (Nat.find_min hex hi)
  have ha (w : Fin p → Fin (3^U)) : StrictAnti (slots w) := by
    intro i j hij
    exact slots_sep w w hij
  rcases lt_or_gt_of_ne hd with hd|hd
  · exact ⟨_,_,d,ha v,ha u,hb v,hb u,hl,hu,fun i hi => (hpre i hi).symm,hd⟩
  · exact ⟨_,_,d,ha u,ha v,hb u,hb v,hl,hu,hpre,hd⟩

end CollatzDeltaOne.Positive.Single.Steering
