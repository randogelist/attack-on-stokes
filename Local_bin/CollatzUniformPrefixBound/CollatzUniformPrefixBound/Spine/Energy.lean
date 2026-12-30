import CollatzUniformPrefixBound.Spine.Block
import CollatzUniformPrefixBound.Spine.Transform

/-!
The energy estimate uses the first moment directly. A fiber of size k
contains k distinct nonnegative integers spaced by D, whose sum is at
least D*k*(k-1)/2. No size truncation of the real offset is necessary.
-/
noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

def massAt {α β : Type} (s : Finset α) (f : α → β) (x : β) : ℝ :=
  ∑ w ∈ s, if f w = x then (1:ℝ) else 0

theorem massAt_card {α β : Type} (s : Finset α) (f : α → β) (x : β) :
    massAt s f x = ((s.filter (fun w => f w = x)).card : ℝ) := by
  rw [massAt, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem massAt_nonneg {α β : Type} (s : Finset α) (f : α → β) (x : β) :
    0 ≤ massAt s f x := by rw [massAt_card]; positivity

theorem massAt_total {α β : Type} [Fintype β] (s : Finset α) (f : α → β) :
    ∑ x, massAt s f x = (s.card : ℝ) := by
  unfold massAt
  rw [sum_comm]
  calc
    _ = ∑ _w ∈ s, (1 : ℝ) := by
      refine sum_congr rfl ?_
      intro w _
      rw [sum_eq_single (f w)]
      · exact if_pos rfl
      · intro x _ hx
        exact if_neg (Ne.symm hx)
      · simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- Distinct quotients in a common residue class. -/
theorem fiber_energy {b D : ℕ} (S : Finset (Word b))
    (inj : Set.InjOn (fun w : Word b => offset w / D) (↑S : Set (Word b))) :
    (D:ℝ) * (S.card:ℝ)^2 ≤ (D:ℝ) * S.card + 2 * ∑ w ∈ S, (offset w : ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image (fun w => offset w / D) h
    let T := S.erase x
    have hsub : T ⊆ S := erase_subset _ _
    have hinj : Set.InjOn (fun w : Word b => offset w / D) (↑T : Set (Word b)) := by
      intro u hu v hv he
      exact inj (hsub hu) (hsub hv) he
    have ht := ih T (erase_ssubset hx) hinj
    have hcard : S.card ≤ offset x / D + 1 := by
      calc
        _ = (S.image (fun w => offset w / D)).card := (card_image_of_injOn inj).symm
        _ ≤ (range (offset x / D + 1)).card := by
          apply card_le_card
          intro y hy
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
          exact mem_range.mpr (Nat.lt_succ_of_le (hmax _ hw))
        _ = _ := card_range _
    have hs : S.card = T.card + 1 := (card_erase_add_one hx).symm
    have hmul : (D : ℝ) * (T.card : ℝ) ≤ (offset x : ℝ) := by
      have hh : T.card ≤ offset x / D := by omega
      exact_mod_cast (Nat.mul_le_mul_left D hh).trans (Nat.mul_div_le (offset x) D)
    have hsum : ∑ w ∈ S, (offset w : ℝ) = (∑ w ∈ T, (offset w : ℝ)) + offset x :=
      (sum_erase_add S (fun w => (offset w : ℝ)) hx).symm
    rw [hs, Nat.cast_add, Nat.cast_one, hsum]
    nlinarith only [ht,hmul]

def pMap (a b h : ℕ) (w : Word b) : Res h := 2^a * (offset w : Res h)
def sMap (a j h : ℕ) (w : Word a) : Res h := 3^j * (offset w : Res h)
def pMass (a b h j : ℕ) := massAt (slice b j) (pMap a b h)
def sMass (a h i j : ℕ) := massAt (slice a i) (sMap a j h)

theorem p_energy (a b h j : ℕ) :
    (3:ℝ)^(h+1) * (∑ x, pMass a b h j x ^ 2) ≤
      (3:ℝ)^(h+1) * 2^b + 2 * ∑ w : Word b, (offset w : ℝ) := by
  let S := slice b j
  let f := pMap a b h
  let D : ℕ := 3^(h+1)
  let T (x : Res h) := S.filter fun w => f w = x
  have he (x : Res h) :
      (3:ℝ)^(h+1) * pMass a b h j x ^ 2 ≤
        (3:ℝ)^(h+1) * pMass a b h j x + 2 * ∑ w ∈ T x, (offset w : ℝ) := by
    have inj : Set.InjOn (fun w : Word b => offset w / D) (↑(T x) : Set (Word b)) := by
      intro u hu v hv hd
      change u ∈ T x at hu
      change v ∈ T x at hv
      change offset u / D = offset v / D at hd
      obtain ⟨hu',hu''⟩ := mem_filter.mp hu
      obtain ⟨hv',hv''⟩ := mem_filter.mp hv
      have hc : Nat.Coprime D (2^a) :=
        ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
      have ht : ((2^a * offset u : ℕ) : Res h) = ((2^a * offset v : ℕ) : Res h) := by
        push_cast
        exact hu''.trans hv''.symm
      have hm : offset u % D = offset v % D :=
        Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
          ((ZMod.natCast_eq_natCast_iff _ _ _).mp ht)
      apply offset_injective u v (((mem_slice u).mp hu').trans ((mem_slice v).mp hv').symm)
      calc
        _ = offset u % D + D * (offset u / D) := (Nat.mod_add_div _ _).symm
        _ = offset v % D + D * (offset v / D) := by rw [hm, hd]
        _ = _ := Nat.mod_add_div _ _
    have ht := fiber_energy (D := D) (T x) inj
    have hc : (D:ℝ) = (3:ℝ)^(h+1) := by simp [D]
    rw [hc] at ht
    have hmass : pMass a b h j x = ((T x).card : ℝ) := by
      rw [pMass, massAt_card]
      apply congrArg (fun s : Finset (Word b) => (s.card : ℝ))
      ext w
      simp only [mem_filter, T, S, f]
    rw [hmass]
    exact ht
  have hf : (∑ x, ∑ w ∈ T x, (offset w : ℝ)) = ∑ w ∈ S, (offset w : ℝ) := by
    simp only [T, sum_filter]
    rw [sum_comm]
    simp
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := univ) (fun x _ => he x)) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf]
  have hm : (∑ x, pMass a b h j x) ≤ (2:ℝ)^b := by
    unfold pMass
    rw [massAt_total]
    exact slice_bound b j
  exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.cast_nonneg _))
      (by norm_num))

theorem p_energy_bound {a b h j : ℕ} (hd : (3:ℝ)^(h+1) ≤ 3^128 * (2:ℝ)^b) :
    (3:ℝ)^(h+1) * (∑ x, pMass a b h j x ^ 2) ≤
       ((3^128 + (b:ℝ)) * (2:ℝ)^b)^2 := by
  refine (p_energy a b h j).trans ?_
  have h₁ : 2 * (∑ w : Word b, (offset w : ℝ)) ≤ (b:ℝ) * (4:ℝ)^b := by
    have h := offset_moment b
    have hm : 0 ≤ (∑ w : Word b, (offset w : ℝ)) :=
      sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith only [h,hm]
  have h₂ : (1:ℝ) ≤ 3^128 + (b:ℝ) :=
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (le_add_of_nonneg_right (by positivity))
  have hs : (4:ℝ)^b = ((2:ℝ)^b)^2 := by
    rw [← pow_mul (2:ℝ) b 2, Nat.mul_comm b 2, pow_mul (2:ℝ) 2 b]
    norm_num
  rw [hs] at h₁
  refine (add_le_add (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (2:ℝ)^b)) h₁).trans ?_
  rw [mul_pow (3^128 + (b:ℝ)) ((2:ℝ)^b) 2]
  calc
    _ = (3^128 + (b:ℝ)) * ((2:ℝ)^b)^2 := by
      rw [add_mul, sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans h₂) h₂) (sq_nonneg _)

end CollatzUniformPrefixBound
end
