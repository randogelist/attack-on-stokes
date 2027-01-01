/- Adapted from Level.Descent.Base.RivalContact by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Base.RivalBits

/-! First contact dates on a trajectory with no repetition. -/

@[expose] public section

open Finset CollatzPosDens.Level.FixedTime

namespace CollatzLocal.Rival

/-- The shortcut orbit of a never repeats. -/
def Ray (a : ℕ) : Prop := Function.Injective fun i : ℕ => tmap^[i] a

/-- From z the first vertex of the ray of a is the one at date i. -/
structure Meets (a i z d : ℕ) : Prop where
  pos : 0 < z
  got : tmap^[d] z = tmap^[i] a
  fresh : ∀ u < d, ∀ j : ℕ, tmap^[u] z ≠ tmap^[j] a

variable {a i j z w d e b : ℕ}

theorem Meets.unique (x : Ray a) (h : Meets a i z d) (h' : Meets a j z e) :
    i = j := by
  rcases lt_trichotomy d e with u | u | u
  · exact (h'.fresh d u i h.got).elim
  · subst e
    exact x (h.got.symm.trans h'.got)
  · exact (h.fresh e u j h'.got).elim

private theorem Meets.after (h : Meets a i z d) (u : b ≤ d) :
    Meets a i (tmap^[b] z) (d - b) := by
  refine ⟨?_, ?_, ?_⟩
  · have ht : ∀ n, 0 < n → 0 < tmap n := by
      intro n hn
      unfold tmap
      split <;> omega
    have hy := h.pos
    clear u
    induction b with
    | zero => exact hy
    | succ b ih => rw [Function.iterate_succ_apply']; exact ht _ ih
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel u, h.got]
  · intro v hv j
    rw [← Function.iterate_add_apply]
    exact h.fresh _ (by omega) j

theorem Meets.inject (x : Ray a) (h : Meets a i z d) (h' : Meets a j w e)
    (h1 : tmap^[b] z = tmap^[b] w) (h2 : min d (b + 1) = min e (b + 1)) :
    i = j := by
  by_cases u : b ≤ d
  · have hp := h.after u
    have hq := h'.after (show b ≤ e by omega)
    rw [h1] at hp
    exact hp.unique x hq
  · have u' : e = d := by omega
    subst e
    rw [← Nat.sub_add_cancel (show d ≤ b by omega),
      Function.iterate_add_apply, Function.iterate_add_apply, h.got, h'.got,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply] at h1
    exact Nat.add_left_cancel (x h1)

/-- Only a sublinear number of dates on a ray can be entered for the
first time by different sources in one octave. -/
theorem contact_bound (x : Ray a) (I : Finset ℕ) (z d : ℕ → ℕ) (b : ℕ)
    (hx : ∀ i ∈ I, Meets a i (z i) (d i))
    (hb : ∀ i ∈ I, 2 ^ b ≤ z i ∧ z i < 2 ^ (b + 1)) :
    (I.card : ℝ) ≤ 5 * (b + 2 : ℝ) * (55 / 28 : ℝ) ^ b := by
  have he : I.card ≤ ((cloud b) ×ˢ range (b + 2)).card := by
    apply card_le_card_of_injOn fun i => (tmap^[b] (z i), min (d i) (b + 1))
    · intro i hi
      obtain ⟨hl, hu⟩ := hb i hi
      rw [pow_succ] at hu
      apply mem_product.mpr
      refine ⟨mem_image.mpr ⟨z i - 2 ^ b, mem_range.mpr (by omega), ?_⟩,
        mem_range.mpr (by dsimp; omega)⟩
      dsimp
      rw [Nat.sub_add_cancel hl]
    · intro i hi j hj hij
      exact (hx i hi).inject x (hx j hj) (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  rw [card_product, card_range] at he
  have h1 : (I.card : ℝ) ≤ (cloud b).card * (b + 2 : ℝ) := by exact_mod_cast he
  calc
    _ ≤ _ := h1
    _ ≤ (5 * (55 / 28 : ℝ) ^ b) * (b + 2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right (image_bound b) (by positivity)
    _ = _ := by ring

private noncomputable def remCharge (b : ℕ) : ℝ :=
  280 * (b + 57 : ℝ) * (55 / 56 : ℝ) ^ b

private theorem rem_step (b : ℕ) :
    remCharge b = 5 * (b + 2 : ℝ) * (55 / 28 : ℝ) ^ b / 2 ^ b + remCharge (b + 1) := by
  unfold remCharge
  rw [mul_div_assoc, ← div_pow, show (55 / 28 : ℝ) / 2 = 55 / 56 by norm_num, pow_succ]
  push_cast
  ring

private theorem sum_cut (x : Ray a) (z d : ℕ → ℕ) (B : ℕ) (I : Finset ℕ)
    (hx : ∀ i ∈ I, Meets a i (z i) (d i)) (hb : ∀ i ∈ I, z i < 2 ^ B) :
    (∑ i ∈ I, 1 / (z i : ℝ)) + remCharge B ≤ 15960 := by
  induction B generalizing I with
  | zero =>
    have hi : I = ∅ := eq_empty_iff_forall_notMem.mpr fun i h =>
      (hx i h).pos.not_ge (Nat.lt_one_iff.mp (by simpa using hb i h)).le
    rw [hi]
    norm_num [remCharge]
  | succ b ih =>
    let J := I.filter fun i => 2 ^ b ≤ z i
    let K := I.filter fun i => ¬2 ^ b ≤ z i
    have hj : ∀ i ∈ J, Meets a i (z i) (d i) :=
      fun i h => hx i (mem_filter.mp h).1
    have hu := contact_bound x J z d b hj (fun i hi =>
      ⟨(mem_filter.mp hi).2, hb i (mem_filter.mp hi).1⟩)
    have hv : ∑ i ∈ J, 1 / (z i : ℝ) ≤ 5 * (b + 2 : ℝ) * (55 / 28 : ℝ) ^ b / 2 ^ b := by
      calc
        _ ≤ ∑ _i ∈ J, 1 / (2 : ℝ) ^ b := by
          refine sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (mem_filter.mp hi).2
        _ = (J.card : ℝ) / (2 : ℝ) ^ b := by simp [div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right hu (by positivity)
    have ht := ih K (fun i h => hx i (mem_filter.mp h).1)
      (fun i h => lt_of_not_ge (mem_filter.mp h).2)
    rw [rem_step b] at ht
    have he : (∑ i ∈ J, 1 / (z i : ℝ)) + (∑ i ∈ K, 1 / (z i : ℝ)) =
        ∑ i ∈ I, 1 / (z i : ℝ) :=
      sum_filter_add_sum_filter_not _ _ _
    linarith

/-- Arbitrarily many different contact dates still have bounded total reciprocal cost. -/
theorem contacts (x : Ray a) (I : Finset ℕ) (z d : ℕ → ℕ)
    (hx : ∀ i ∈ I, Meets a i (z i) (d i)) : ∑ i ∈ I, 1 / (z i : ℝ) ≤ 15960 := by
  let B := I.sup z
  have hb : ∀ i ∈ I, z i < 2 ^ B :=
    fun i hi => (le_sup hi).trans_lt (Nat.lt_two_pow_self)
  have h := sum_cut x z d B I hx hb
  exact le_trans (le_add_of_nonneg_right (by unfold remCharge; positivity)) h

end CollatzLocal.Rival
