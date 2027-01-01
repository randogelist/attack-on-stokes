import CollatzDeltaOne.Positive.Windows.Spaced

/-!
Insert W copies of the central binomial coefficient into the row.
Each selected weight can now use its entire right translate of length W,
including translates which cross the middle. Spacing makes these
translates disjoint. Only one central atom is charged for the whole row.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Peak
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open CollatzDeltaOne.Positive.TowardOne.Fan
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- Elementary upper Wallis bound, keeping all quantities squared. -/
private theorem central_sq3 (l : ℕ) :
    (Nat.centralBinom l : ℝ)^2 * (3*(l:ℝ)+1) ≤ ((4:ℝ)^l)^2 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have hrec : ((l:ℝ)+1) * (Nat.centralBinom (l+1) : ℝ) =
        2 * (2*(l:ℝ)+1) * (Nat.centralBinom l : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ l
    have hstep : (2*(2*(l:ℝ)+1))^2 * (3*(l:ℝ)+4) ≤ 16*((l:ℝ)+1)^2 * (3*(l:ℝ)+1) := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) l]
    rw [Nat.cast_succ, pow_succ (4:ℝ)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((l:ℝ)+1)^2)
    calc
      _ = (((l:ℝ)+1) * (Nat.centralBinom (l+1) : ℝ))^2 * (3*(l:ℝ)+4) := by ring
      _ = ((2*(2*(l:ℝ)+1))^2 * (3*(l:ℝ)+4)) * (Nat.centralBinom l : ℝ)^2 := by
        rw [hrec]; ring
      _ ≤ 16*((l:ℝ)+1)^2 * (3*(l:ℝ)+1) * (Nat.centralBinom l : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
      _ = (16*((l:ℝ)+1)^2) * ((Nat.centralBinom l : ℝ)^2 * (3*(l:ℝ)+1)) := by ring
      _ ≤ (16*((l:ℝ)+1)^2) * ((4:ℝ)^l)^2 :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

private def padded (l W j : ℕ) : ℕ :=
  if j < l then Nat.choose (2*l) j
  else if j < l+W then Nat.centralBinom l
  else Nat.choose (2*l) (j-W)

private theorem padded_sum (l W : ℕ) :
    (∑ j ∈ range (2*l+1+W), padded l W j) = 4^l + W * Nat.centralBinom l := by
  have h₁ : (∑ j ∈ range l, padded l W j) = ∑ j ∈ range l, Nat.choose (2*l) j := by
    refine sum_congr rfl ?_
    intro j hj
    rw [padded, if_pos (mem_range.mp hj)]
  have h₂ : (∑ j ∈ range W, padded l W (l+j)) = W * Nat.centralBinom l := by
    calc
      _ = ∑ _j ∈ range W, Nat.centralBinom l := by
        refine sum_congr rfl ?_
        intro j hj
        have := mem_range.mp hj
        rw [padded, if_neg (by omega), if_pos (by omega)]
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  have h₃ : (∑ j ∈ range (l+1), padded l W (l+W+j)) =
      ∑ j ∈ range (l+1), Nat.choose (2*l) (l+j) := by
    refine sum_congr rfl ?_
    intro j _
    rw [padded, if_neg (by omega), if_neg (by omega), show l+W+j-W = l+j by omega]
  have hrow : (∑ j ∈ range l, Nat.choose (2*l) j) +
      (∑ j ∈ range (l+1), Nat.choose (2*l) (l+j)) = 4^l := by
    rw [← sum_range_add (Nat.choose (2*l)) l (l+1), show l+(l+1) = 2*l+1 by omega,
      Nat.sum_range_choose, pow_mul] <;> norm_num
  rw [show 2*l+1+W = l+W+(l+1) by omega, sum_range_add, sum_range_add (padded l W) l W,
    h₁, h₂, h₃, add_right_comm, hrow]

private theorem padded_mass {l W : ℕ} (S : Finset ℕ) (hs : Spaced W S)
    (hl : ∀ p ∈ S, p ≤ 2*l) :
    (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ 4^l + W * Nat.centralBinom l := by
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
  have hsub : U.image f ⊆ range (2*l+1+W) := by
    intro a ha
    obtain ⟨⟨p,i⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hp,hi⟩ := mem_product.mp h
    have h1 := hl p hp
    have h2 : i < W := mem_range.mp hi
    exact mem_range.mpr (show p+i < 2*l+1+W by omega)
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
    _ ≤ ∑ a ∈ U, padded l W (f a) := by
      refine sum_le_sum ?_
      rintro ⟨p,i⟩ h
      obtain ⟨hp,hi⟩ := mem_product.mp h
      have hp' := hl p hp
      have hi' : i < W := mem_range.mp hi
      change Nat.choose (2*l) p ≤ padded l W (p+i)
      unfold padded
      split
      · exact hmon p i (by omega)
      · split
        · exact Nat.choose_le_centralBinom p l
        · have hs' := hmon (2*l-p) (W-i) (by omega)
          rw [Nat.choose_symm hp', show 2*l-p+(W-i) = 2*l-(p+i-W) by omega,
            Nat.choose_symm (show p+i-W ≤ 2*l by omega)] at hs'
          exact hs'
    _ = ∑ j ∈ U.image f, padded l W j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ range (2*l+1+W), padded l W j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = _ := padded_sum l W

theorem spaced_mass_one_peak {l W K : ℕ} (hl : (K*W)^2 ≤ 3*l)
    (S : Finset ℕ) (hs : Spaced W S) (hp : ∀ p ∈ S, p ≤ 2*l) :
    K * (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ (K+1) * 4^l := by
  have h : (K*W) * Nat.centralBinom l ≤ 4^l := by
    have hc : ((K:ℝ)*W)^2 ≤ 3*(l:ℝ)+1 := by
      exact_mod_cast hl.trans (Nat.le_succ (3*l))
    have hr : ((K:ℝ)*W) * (Nat.centralBinom l : ℝ) ≤ (4:ℝ)^l := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_comm]
      exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans (central_sq3 l)
    exact_mod_cast hr
  rw [mul_assoc, Nat.succ_mul K (4^l)]
  refine (Nat.mul_le_mul_left K (padded_mass S hs hp)).trans ?_
  rw [Nat.mul_add K (4^l) (W * Nat.centralBinom l), ← Nat.mul_assoc K W]
  exact Nat.add_le_add_left h _

theorem card_from {α : Type} {l W K : ℕ} (hk : 0 < K) (hw : 0 < W)
    (bound : ∀ S : Finset ℕ, Spaced W S → (∀ p ∈ S, p ≤ 2*l) →
      K * (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ (K+1) * 4^l)
    (T : Finset α) (u : α → Word (2*l)) (hin : Set.InjOn u ↑T)
    (hs : ∀ w ∈ T, ∀ v ∈ T, wt (u v) < wt (u w) → W ≤ wt (u w) - wt (u v)) :
    (T.card:ℝ) ≤ (4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*(W:ℝ))) := by
  let Q := T.image (fun w => wt (u w))
  have hsp : Spaced W Q := by
    intro p hp q hq hlt
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact hs w hw v hv hlt
  have hmass := bound Q hsp (by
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
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_left_comm _ (K:ℝ), ← mul_assoc,
    mul_comm ((4:ℝ)^l) ((K:ℝ)+1)]
  exact_mod_cast (Nat.mul_le_mul_right W (Nat.mul_le_mul_left K hc')).trans hmass

theorem peak_card {α : Type} {l W K : ℕ} (hk : 0 < K) (hw : 0 < W)
    (hl : (K*W)^2 ≤ 3*l)
    (T : Finset α) (u : α → Word (2*l)) (hin : Set.InjOn u ↑T)
    (hs : ∀ w ∈ T, ∀ v ∈ T, wt (u v) < wt (u w) → W ≤ wt (u w) - wt (u v)) :
    (T.card:ℝ) ≤ (4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*(W:ℝ))) := by
  exact card_from hk hw (spaced_mass_one_peak hl) T u hin hs

def peakCost (g K : ℕ) : ℝ :=
  averageCost g (((K:ℝ)+1) / ((K:ℝ) * ((2^(2*g-3):ℕ):ℝ))) 2

private theorem peak_odd {K : ℕ} (hk : 0 < K) (W : ℕ) (hW : 0 < W) (l : ℕ) (x y : ℝ) (hy : 0 ≤ y) :
    (4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*((2*W:ℕ):ℝ))) * (4*x+y) ≤
      (4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*(W:ℝ))) * (2*x+y) := by
  have hp : (0:ℝ) < W := by exact_mod_cast hW
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = (4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*(W:ℝ))) * (2*x+y/2) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (by linarith)) (by positivity)

/-- Even starts use two classes at the root. Odd starts use four but
the leaf spacing doubles, paying for the additional two classes. -/
theorem peak_estimate {g L K : ℕ} (hk : 0 < K) (hg : 2 ≤ g)
    (hw : (K*(2*2^(2*g-3)))^2 ≤ 3*L) :
    MiddleEstimate g L (((K:ℝ)+1) / ((K:ℝ) * ((2^(2*g-3):ℕ):ℝ))) 2 := by
  intro α r l star c hc hs hl S u hin b m h hb h0 F hf hprod
  let W := (2:ℕ)^(2*g-3)
  have hW : 0 < W := by unfold W; positivity
  have hl₂ : (K*(2*W))^2 ≤ 3*l := hw.trans (Nat.mul_le_mul_left 3 hl)
  by_cases he : (2:ℤ) ∣ star
  · have hl₁ : (K*W)^2 ≤ 3*l := (Nat.pow_le_pow_left (Nat.mul_le_mul_left K (by omega : W ≤ 2*W)) 2).trans hl₂
    simpa only [Nat.cast_ofNat] using
      middle_from (α := α) (star := star) (l := l) (r := r) hc hg 2 W
        ((4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*(W:ℝ)))) (by decide) (by positivity)
        (fun p => initial_even star p he)
        (by intro p q hlt hd; exact spacing hg hs hlt hd)
        (fun T v hi hv => peak_card hk hW hl₁ T v hi hv)
        S u hin b m h hb h0 F hf hprod
  · have eq : 2*W = 2^(2*g-2) := by
      unfold W
      rw [← pow_succ',show 2*g-3+1 = 2*g-2 by omega]
    refine le_trans ?_ (peak_odd hk W hW l (∏ i ∈ range (g-2), cost (c (2+i+1)))
      ((2*g+10:ℕ):ℝ) (by positivity))
    simpa only [Nat.cast_ofNat] using
      middle_from (α := α) (star := star) (l := l) (r := r) hc hg 4 (2*W)
        ((4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*((2*W:ℕ):ℝ)))) (by decide) (by positivity)
        (initial_residue star)
        (by intro p q hlt hd; rw [eq]; exact spacing_odd hg he hlt hd)
        (fun T v hi hv => peak_card hk (by positivity) hl₂ T v hi hv)
        S u hin b m h hb h0 F hf hprod

#print axioms peak_estimate
end CollatzDeltaOne.Positive.Windows.Peak
end
