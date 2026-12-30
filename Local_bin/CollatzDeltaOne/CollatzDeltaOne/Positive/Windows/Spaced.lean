import CollatzDeltaOne.Positive.TowardOne.Combine

/-!
Each family of translates occupies just one open half of the binomial
distribution. On each side only one point may need the atom bound.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Window
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem open_half_mass (l : ℕ) :
    2 * (∑ p ∈ range l, Nat.choose (2*l) p) ≤ 4^l := by
  let f := fun p : ℕ => 2*l-p
  have hinj : Set.InjOn f (↑(range l) : Set ℕ) := by
    intro p hp q hq he
    have hp' := mem_range.mp hp
    have hq' := mem_range.mp hq
    unfold f at he
    omega
  have hd : Disjoint (range l) ((range l).image f) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hq
    have h₁ := mem_range.mp hp
    have h₂ := mem_range.mp hq'
    unfold f at h₁
    omega
  have hs : range l ∪ (range l).image f ⊆ range (2*l+1) := by
    intro p hp
    apply mem_range.mpr
    rcases mem_union.mp hp with h|h
    · have h' := mem_range.mp h
      omega
    · obtain ⟨q, _, rfl⟩ := mem_image.mp h
      unfold f
      omega
  have he : (∑ p ∈ (range l).image f, Nat.choose (2*l) p) =
      ∑ p ∈ range l, Nat.choose (2*l) p := by
    rw [sum_image hinj]
    refine sum_congr rfl ?_
    intro p hp
    exact Nat.choose_symm (show p ≤ 2*l by have := mem_range.mp hp; omega)
  calc
    _ = ∑ p ∈ range l ∪ (range l).image f, Nat.choose (2*l) p := by
      rw [sum_union hd, he, two_mul]
    _ ≤ ∑ p ∈ range (2*l+1), Nat.choose (2*l) p :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ = 4^l := by rw [Nat.sum_range_choose,pow_mul] <;> norm_num

private theorem open_half_tail {l W : ℕ} (S : Finset ℕ) (hs : Spaced W S)
    (hl : ∀ p ∈ S, p+W ≤ l) :
    (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ ∑ k ∈ range l, Nat.choose (2*l) k := by
  let f : ℕ × ℕ → ℕ := fun a => a.1 + a.2
  let U := S ×ˢ range W
  have hinj : Set.InjOn f (↑U : Set (ℕ × ℕ)) := by
    rintro ⟨p,i⟩ hpi ⟨q,j⟩ hqj he
    obtain ⟨hp,hi⟩ := mem_product.mp hpi
    obtain ⟨hq,hj⟩ := mem_product.mp hqj
    have hi' : i < W := mem_range.mp hi
    have hj' : j < W := mem_range.mp hj
    change p+i = q+j at he
    have hpq : p = q := by
      rcases lt_trichotomy p q with h|h|h
      · have := hs q hq p hp h
        omega
      · exact h
      · have := hs p hp q hq h
        omega
    exact Prod.ext hpq (show i=j by omega)
  have hsub : U.image f ⊆ range l := by
    intro a ha
    obtain ⟨⟨p,i⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hp,hi⟩ := mem_product.mp h
    have h1 := hl p hp
    have h2 : i < W := mem_range.mp hi
    exact mem_range.mpr (show p+i < l by omega)
  have hmon (p i : ℕ) (hi : p+i ≤ l) :
      Nat.choose (2*l) p ≤ Nat.choose (2*l) (p+i) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  calc
    _ = ∑ a ∈ U, Nat.choose (2*l) a.1 := by
      unfold U
      rw [sum_product]
      simp only [sum_const,card_range,smul_eq_mul,← mul_sum,mul_comm W,sum_mul]
    _ ≤ ∑ a ∈ U, Nat.choose (2*l) (f a) := by
      refine sum_le_sum ?_
      rintro ⟨p,i⟩ h
      obtain ⟨hp,hi⟩ := mem_product.mp h
      have h1 := hl p hp
      have h2 : i < W := mem_range.mp hi
      exact hmon p i (by omega)
    _ = ∑ k ∈ U.image f, Nat.choose (2*l) k := (sum_image hinj).symm
    _ ≤ ∑ k ∈ range l, Nat.choose (2*l) k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem open_half_side {l W : ℕ} (_hw : 0 < W) (hw' : (8*W)^2 ≤ l)
    (S : Finset ℕ) (hs : Spaced W S) (hl : ∀ p ∈ S, p ≤ l) :
    8 * ((∑ p ∈ S, Nat.choose (2*l) p) * W) ≤ 5 * 4^l := by
  let F := fun p : ℕ => p+W ≤ l
  have hf := open_half_tail (l := l) (S.filter F)
    (fun p hp q hq => hs p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have hfar := (Nat.mul_le_mul_left 2 hf).trans (open_half_mass l)
  let N := S.filter (fun p => ¬ F p)
  have hn : N.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    unfold F at hp' hq'
    have h1 := hl p hp
    have h2 := hl q hq
    rcases lt_trichotomy p q with h|h|h
    · have := hs q hq p hp h
      omega
    · exact h
    · have := hs p hp q hq h
      omega
  have ha (p : ℕ) : Nat.choose (2*l) p * (8*W) ≤ 4^l := by
    have hm : ((8*W:ℕ):ℝ) ≤ Real.sqrt ((l:ℝ)+1) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast hw'.trans (Nat.le_succ l)
    have h := slice_atom l p
    rw [slice_card] at h
    have hu := (le_div_iff₀ (by positivity : 0 < Real.sqrt ((l:ℝ)+1))).mp
      h
    exact_mod_cast (mul_le_mul_of_nonneg_left hm
      (Nat.cast_nonneg (α := ℝ) (Nat.choose (2*l) p))).trans hu
  have hnear : (∑ p ∈ N, Nat.choose (2*l) p) * (8*W) ≤ 4^l := by
    rw [sum_mul]
    refine (sum_le_sum (s := N) (fun p _ => ha p)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hn).trans_eq (one_mul _)
  rw [mul_left_comm _ (8:ℕ) W] at hnear
  rw [← sum_filter_add_sum_filter_not S F, add_mul]
  have finish (x y z : ℕ) (hx : 2*x ≤ z) (hy : 8*y ≤ z) :
      8*(x+y) ≤ 5*z := by omega
  exact finish _ _ _ hfar hnear

theorem spaced_mass_sharp {l W : ℕ} (hw : 0 < W) (hw' : (8*W)^2 ≤ l)
    (S : Finset ℕ) (hs : Spaced W S) (hl : ∀ p ∈ S, p ≤ 2*l) :
    4 * (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ 5 * 4^l := by
  let F := fun p => p ≤ l
  let U := S.filter (fun p => ¬ F p)
  let f := fun p => 2*l-p
  have hinj : Set.InjOn f (↑U : Set ℕ) := by
    intro p hp q hq he
    have h1 := hl p (mem_filter.mp hp).1
    have h2 := hl q (mem_filter.mp hq).1
    unfold f at he
    omega
  have hr : Spaced W (U.image f) := by
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    have hp' := (mem_filter.mp hp).1
    have hq' := (mem_filter.mp hq).1
    have h1 := hl p hp'
    have h2 := hl q hq'
    unfold f
    intro he
    have := hs q hq' p hp' (by omega)
    omega
  have hleft := open_half_side hw hw' (S.filter F)
    (fun p hp q hq => hs p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have hright := open_half_side hw hw' (U.image f) hr (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hh := (mem_filter.mp hp).2
    unfold F at hh
    unfold f
    omega)
  have he : (∑ p ∈ U.image f, Nat.choose (2*l) p) = ∑ p ∈ U, Nat.choose (2*l) p := by
    rw [sum_image hinj]
    exact sum_congr rfl fun p hp => Nat.choose_symm (hl p (mem_filter.mp hp).1)
  rw [he] at hright
  rw [Nat.mul_assoc 4 _ W, ← sum_filter_add_sum_filter_not S F, add_mul]
  have finish (x y z : ℕ) (hx : 8*x ≤ 5*z) (hy : 8*y ≤ 5*z) :
      4*(x+y) ≤ 5*z := by omega
  exact finish _ _ _ hleft hright

theorem spacing_odd {g p q : ℕ} {b : ℤ} (hg : 2 ≤ g) (hb : ¬ (2:ℤ) ∣ b)
    (hle : q < p) (h : (4:ℤ)^g ∣ b*3^p - b*3^q) : 2^(2*g-2) ≤ p-q := by
  have he : b*3^p - b*3^q = 3^q * (b*(3^(p-q)-1)) := by
    have heq : (3:ℤ)^p = 3^q * 3^(p-q) := by rw [← pow_add, Nat.add_sub_of_le hle.le]
    rw [heq]
    ring
  rw [he, four_eq] at h
  have hodd : ∃ w : ℤ, b = 2*w+1 := ⟨b/2, by omega⟩
  have hd := cancel_odd hodd (cancel_odd (odd_three q) h)
  rw [← four_eq g] at hd
  exact Nat.le_of_dvd (by omega) ((order_four g (p-q) hg).mp hd)

theorem initial_even (star : ℤ) (p : ℕ) (hs : (2:ℤ) ∣ star) :
    star*3^p ≡ star*3^(p%2) [ZMOD (4:ℤ)^2] := by
  obtain ⟨v,rfl⟩ := hs
  have h : (3:ℤ)^2 ≡ 1 [ZMOD (8:ℤ)] := by decide
  have he := h.pow (p/2)
  rw [one_pow] at he
  have h0 : v*3^(p%2) ≡ v*3^(p%2) [ZMOD (8:ℤ)] := rfl
  have hp := h0.mul he
  rw [mul_one,mul_assoc,← pow_mul,← pow_add,Nat.mod_add_div] at hp
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hp
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k, ?_⟩
  linear_combination 2 * hk

theorem sparse_card_sharp {α : Type} {l W : ℕ} (hw : 0 < W) (hl : (8*W)^2 ≤ l)
    (T : Finset α) (u : α → Word (2*l)) (hin : Set.InjOn u ↑T)
    (hs : ∀ w ∈ T, ∀ v ∈ T, wt (u v) < wt (u w) → W ≤ wt (u w) - wt (u v)) :
    (T.card:ℝ) ≤ (4:ℝ)^l * (5 / (4*(W:ℝ))) := by
  let Q := T.image (fun w => wt (u w))
  have hsp : Spaced W Q := by
    intro p hp q hq hlt
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact hs w hw v hv hlt
  have hmass := spaced_mass_sharp hw hl Q hsp (by
    intro p hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp hp
    exact wt_le (u w))
  have hsub : T.image u ⊆ Q.biUnion (CollatzUniformPrefixBound.slice (2*l)) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨wt (u w),mem_image_of_mem _ hw,(mem_slice (u w)).mpr rfl⟩
  have hc' : T.card ≤ ∑ j ∈ Q, (CollatzUniformPrefixBound.slice (2*l) j).card := by
    rw [← card_image_of_injOn hin]
    exact (card_le_card hsub).trans (by apply card_biUnion_le)
  simp only [slice_card] at hc'
  have hd : (0:ℝ) < W := by exact_mod_cast hw
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_left_comm _ (4:ℝ), ← mul_assoc,
    mul_comm ((4:ℝ)^l) 5]
  exact_mod_cast (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 4 hc')).trans hmass

end CollatzDeltaOne.Positive.TowardOne.Window

namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def sharpCost (g : ℕ) : ℝ :=
  averageCost g (5 / (4 * ((2^(2*g-3):ℕ):ℝ))) 2

private theorem scale_odd (W : ℕ) (hW : 0 < W) (l : ℕ) (x y : ℝ) (hy : 0 ≤ y) :
    (4:ℝ)^l * (5 / (4*((2*W:ℕ):ℝ))) * (4*x+y) ≤
      (4:ℝ)^l * (5 / (4*(W:ℝ))) * (2*x+y) := by
  have hp : (0:ℝ) < W := by exact_mod_cast hW
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = (4:ℝ)^l * (5 / (4*(W:ℝ))) * (2*x+y/2) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (by linarith)) (by positivity)

/-- Even starts use two classes at the root. Odd starts use four but
the leaf spacing doubles, paying for the additional two classes. -/
theorem sharp_estimate {g L : ℕ} (hg : 2 ≤ g) (hw : (16*2^(2*g-3))^2 ≤ L) :
    MiddleEstimate g L (5 / (4 * ((2^(2*g-3):ℕ):ℝ))) 2 := by
  intro α r l star c hc hs hl S u hin b m h hb h0 F hf hprod
  let W := (2:ℕ)^(2*g-3)
  have hW : 0 < W := by unfold W; positivity
  have hl₂ : (8*(2*W))^2 ≤ l := by
    rw [← mul_assoc]
    exact hw.trans hl
  by_cases he : (2:ℤ) ∣ star
  · have hl₁ : (8*W)^2 ≤ l := (Nat.pow_le_pow_left (by omega) 2).trans hl₂
    simpa only [Nat.cast_ofNat] using
      middle_from (α := α) (star := star) (l := l) (r := r) hc hg 2 W
        ((4:ℝ)^l * (5 / (4*(W:ℝ)))) (by decide) (by positivity)
        (fun p => initial_even star p he)
        (by intro p q hlt hd; exact spacing hg hs hlt hd)
        (fun T v hi hv => sparse_card_sharp hW hl₁ T v hi hv)
        S u hin b m h hb h0 F hf hprod
  · have eq : 2*W = 2^(2*g-2) := by
      unfold W
      rw [← pow_succ',show 2*g-3+1 = 2*g-2 by omega]
    refine le_trans ?_ (scale_odd W hW l (∏ i ∈ range (g-2), cost (c (2+i+1)))
      ((2*g+10:ℕ):ℝ) (by positivity))
    simpa only [Nat.cast_ofNat] using
      middle_from (α := α) (star := star) (l := l) (r := r) hc hg 4 (2*W)
        ((4:ℝ)^l * (5 / (4*((2*W:ℕ):ℝ)))) (by decide) (by positivity)
        (initial_residue star)
        (by intro p q hlt hd; rw [eq]; exact spacing_odd hg he hlt hd)
        (fun T v hi hv => sparse_card_sharp (by positivity) hl₂ T v hi hv)
        S u hin b m h hb h0 F hf hprod

end CollatzDeltaOne.Positive.TowardOne.Fan
end
