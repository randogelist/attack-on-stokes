import CollatzUniformPrefixBound.Spine.Carry
import CollatzUniformPrefixBound.Spine.Block

/-! Fair pairs in the intervening window. Each estimate counts words without
conditioning on the run or on the global good event. The history and the
counts in the following window are fixed throughout sparse_paths. -/

namespace CollatzUniformPrefixBound.Carry
open Finset
open scoped Classical
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem slice_card (t j : ℕ) : (slice t j).card = Nat.choose t j := by
  have he (n i : ℕ) :
      (slice n i).card = ∑ w : Word n, if wt w = i then 1 else 0 := by
    rw [← sum_filter]
    simp [slice]
  rw [he]
  induction t generalizing j with
  | zero =>
    cases j <;> simp [wt]
  | succ t ih =>
    rw [sum_cons]
    cases j with
    | zero =>
      simpa [wt_head, Bool.toNat_false, Bool.toNat_true] using ih 0
    | succ j =>
      simp only [wt_head, Bool.toNat_false, Bool.toNat_true, add_zero,
        Nat.add_right_cancel_iff, sum_add_distrib, ih, Nat.choose_succ_succ]
      exact add_comm _ _

/-- Elementary upper Wallis bound, keeping all quantities squared. -/
theorem central_sq (l : ℕ) :
    (Nat.centralBinom l : ℝ)^2 * (l+1:ℝ) ≤ ((4:ℝ)^l)^2 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have hrec : ((l:ℝ)+1) * (Nat.centralBinom (l+1) : ℝ) =
        2 * (2*(l:ℝ)+1) * (Nat.centralBinom l : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ l
    have hstep : (2*(2*(l:ℝ)+1))^2 * ((l:ℝ)+2) ≤ 16*((l:ℝ)+1)^3 := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) l]
    rw [Nat.cast_succ, pow_succ (4:ℝ)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((l:ℝ)+1)^2)
    calc
      _ = (((l:ℝ)+1) * (Nat.centralBinom (l+1) : ℝ))^2 * ((l:ℝ)+2) := by ring
      _ = ((2*(2*(l:ℝ)+1))^2 * ((l:ℝ)+2)) * (Nat.centralBinom l : ℝ)^2 := by
        rw [hrec]; ring
      _ ≤ 16*((l:ℝ)+1)^3 * (Nat.centralBinom l : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
      _ = (16*((l:ℝ)+1)^2) * ((Nat.centralBinom l : ℝ)^2 * ((l:ℝ)+1)) := by ring
      _ ≤ (16*((l:ℝ)+1)^2) * ((4:ℝ)^l)^2 :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- Any atom of the sum of 2l fair bits contains at most 4^l/√(l+1) words. -/
theorem slice_atom (l j : ℕ) :
    ((slice (2*l) j).card : ℝ) ≤ (4:ℝ)^l / Real.sqrt ((l:ℝ)+1) := by
  rw [slice_card]
  have hmid : (Nat.choose (2*l) j : ℝ) ≤ Nat.centralBinom l := by
    exact_mod_cast Nat.choose_le_centralBinom j l
  refine hmid.trans ((le_div_iff₀ (by positivity : 0 < Real.sqrt ((l:ℝ)+1))).mpr ?_)
  have hs : ((Nat.centralBinom l : ℝ) * Real.sqrt ((l:ℝ)+1))^2 ≤ ((4:ℝ)^l)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact central_sq l
  exact le_of_sq_le_sq hs (by positivity)

/-- The total number of intervening words covered by sparse exponents,
for a fixed history and a fixed count pattern in the next g pairs. -/
theorem sparse_paths {D star : ℤ} {c : ℕ → ℕ} {g r K l : ℕ}
    (hr : 17 ≤ r) (hg : r ≤ 2^g) (hb : ¬ (4:ℤ) ∣ star)
    (hD : 0 < D) (hc : ∀ j < g, c j ≤ 2) (hl : l ≤ r)
    (S : Finset (Word (2*l))) (hS : ∀ w ∈ S, Admits D star c g K (wt w)) :
    (S.card : ℝ) ≤ (13*(g:ℝ)+1)^K * ((4:ℝ)^l / Real.sqrt ((l:ℝ)+1)) := by
  let T := S.image (fun w => wt w)
  have ht : T.card ≤ (13*g+1)^K := by
    apply sparse_count (D := D) (c := c) hr hg hb hD hc
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    exact ⟨(wt_le w).trans (by omega),hS w hw⟩
  have hs : S ⊆ T.biUnion (slice (2*l)) := by
    intro w hw
    exact mem_biUnion.mpr ⟨wt w,mem_image_of_mem _ hw,(mem_slice w).mpr rfl⟩
  have hsum : S.card ≤ ∑ j ∈ T, (slice (2*l) j).card :=
    (card_le_card hs).trans (by apply card_biUnion_le)
  calc
    _ ≤ ∑ j ∈ T, ((slice (2*l) j).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _j ∈ T, (4:ℝ)^l / Real.sqrt ((l:ℝ)+1) :=
      sum_le_sum (fun j _ => slice_atom l j)
    _ = (T.card : ℝ) * ((4:ℝ)^l / Real.sqrt ((l:ℝ)+1)) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

/-- An early exit forces 4·4^l ≤ 9·3^wt. Tilt by 7/4 to bound the number of
these words exponentially. The constant 121/128 is (1+7/4)^2 / 8. -/
theorem early_paths {l : ℕ} (S : Finset (Word (2*l)))
    (hS : ∀ w ∈ S, 4*(4:ℤ)^l ≤ 9*3^(wt w)) :
    (S.card : ℝ) ≤ (4:ℝ)^l * (3/2) * (121/128)^l := by
  have hw (w : Word (2*l)) (h : w ∈ S) :
      2 * (2:ℝ)^l ≤ 3 * (7/4:ℝ)^wt w := by
    have hr : 4*(4:ℝ)^l ≤ 9*3^(wt w) := by
      have hc : (((4*(4:ℤ)^l : ℤ)) : ℝ) ≤ ((9*3^(wt w) : ℤ) : ℝ) := Int.cast_le.mpr (hS w h)
      push_cast at hc
      exact hc
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = 4*(4:ℝ)^l := by rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]; norm_num
      _ ≤ _ := hr
      _ ≤ 9 * ((7/4:ℝ)^2)^(wt w) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (wt w) 2]; norm_num
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(2:ℝ)^l)
  calc
    _ = ∑ _w ∈ S, 2*(2:ℝ)^l := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ w ∈ S, 3 * (7/4:ℝ)^wt w := sum_le_sum hw
    _ ≤ ∑ w : Word (2*l), 3 * (7/4:ℝ)^wt w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = 3 * (1+(7/4:ℝ))^(2*l) := by rw [← mul_sum,weight_moment]
    _ = 3 * ((4:ℝ)*(121/128)*2)^l := by
      rw [pow_mul, show (1+(7/4:ℝ))^2 = 4*(121/128)*2 by norm_num]
    _ = _ := by rw [mul_pow, mul_pow]; ring

end
end CollatzUniformPrefixBound.Carry
