import CollatzDeltaOne.Positive.TowardOne.Forcing

/-!
Expose twice as many disjoint blocks as the number needed to find a
carry-free one. At least half the origins work for each sparse history.
Double counting with the original word weights costs a factor of two.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Either a large early count occurs, or cancellation is exact at the
predicted exit. Both alternatives leave the same room for the next test. -/
def Branch (r g n u L : ℕ) (z : ℤ) (w : Word (2*n)) (b : Word (2*n) → ℕ → ℤ) : Prop :=
  L ≤ depth z ∧ u+depth z+(g+1) ≤ n ∧
    ((∃ l : ℕ, L ≤ l ∧ l < depth z ∧
      4*(4:ℤ)^l ≤ 9 * 3^(∑ i ∈ range l, pc w (u+i))) ∨
      b w (u+depth z) = reduced z * 3^(wt (cut u (depth z) w)))

private theorem branch_origin {r n g u L : ℕ} (w : Word (2*n))
    (b : Word (2*n) → ℕ → ℤ) {m : ℕ → ℤ}
    (h : Chain (3^(r+1)) (pc w) (b w) m n)
    (hb : Centered (3^(r+1)) (b w) n) (hne : b w u ≠ 0)
    (hu : u+L ≤ n) (hroom : u+depth (b w u)+(g+1) ≤ n)
    (hzero : ∀ i < L, m (u+i) = 0) :
    Branch r g n u L (b w u) w b := by
  obtain ⟨hs,_,_,hv⟩ := depth_spec hne (hb u (by omega))
  have hl := (hv L).mp (by simpa only [Nat.add_zero] using
    (zero_run (h.window hu) hzero).1)
  refine ⟨hl,hroom,?_⟩
  by_cases he : ∃ i : ℕ, i < depth (b w u) ∧ m (u+i) ≠ 0
  · let l := Nat.find he
    have hlt : l < depth (b w u) := (Nat.find_spec he).1
    have hm : m (u+l) ≠ 0 := (Nat.find_spec he).2
    have hLl : L ≤ l := le_of_not_gt (fun h' => hm (hzero l h'))
    have hz : ∀ i < l, m (u+i) = 0 := by
      intro i hi
      by_contra hm'
      exact Nat.find_min he hi ⟨by omega,hm'⟩
    have hwin : u+(l+1) ≤ n := by omega
    have hdv : (4:ℤ)^(l+1) ∣ b w (u+0) := (hv (l+1)).mpr hlt
    have h' := early_exit (l := l) (c := fun i => pc w (u+i))
      (b := fun i => b w (u+i)) (m := fun i => m (u+i))
      (by positivity : 0 < (3:ℤ)^(r+1)) (odd_three (r+1))
      (pc_le_two w (u+l)) (h.window hwin) (hb.window hwin) hz hm hdv
    exact Or.inl ⟨l,hLl,hlt,h'.2.2⟩
  · have hz : ∀ i < depth (b w u), m (u+i) = 0 :=
      fun i hi => by by_contra hm; exact he ⟨i,hi,hm⟩
    have hwin : u+depth (b w u) ≤ n := by omega
    have hx := run_end (h.window hwin) hz hs
    right
    rw [cut_wt]
    exact hx

private theorem many_origins {r n g K L : ℕ}
    (hfit : 2*K*L + 23*(r+1)/29 + (g+1) ≤ n) (hL : 1 ≤ L)
    (w : Word (2*n)) (b : Word (2*n) → ℕ → ℤ) {m : ℕ → ℤ}
    (h : Chain (3^(r+1)) (pc w) (b w) m n)
    (hb : Centered (3^(r+1)) (b w) n) (hne : ∀ i ≤ n, b w i ≠ 0)
    (hk : (nz m n).card ≤ K) :
    K ≤ ((range (2*K)).filter fun a => Branch r g n (a*L) L (b w (a*L)) w b).card := by
  let P := fun a : ℕ => Branch r g n (a*L) L (b w (a*L)) w b
  have hs : ((range (2*K)).filter fun a => ¬ P a) ⊆ (nz m n).image (fun i => i/L) := by
    intro a ha
    obtain ⟨ha,hbad⟩ := mem_filter.mp ha
    have ha' : a+1 ≤ 2*K := mem_range.mp ha
    have h1 := Nat.mul_le_mul_right L ha'
    rw [Nat.succ_mul] at h1
    have hne' := hne (a*L) (by omega)
    have hlen := Window.depth_room hne' (hb (a*L) (by omega))
    by_contra hout
    apply hbad
    refine branch_origin (r := r) (u := a*L) (g := g) (L := L) w b h hb hne'
      (by omega) (by omega) ?_
    intro i hi
    by_contra hm
    have he : (a*L+i)/L = a := by
      rw [mul_comm a L, Nat.mul_add_div hL, Nat.div_eq_of_lt hi, add_zero]
    exact hout (mem_image.mpr ⟨a*L+i,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,he⟩)
  have hh := (card_le_card hs).trans (card_image_le.trans hk)
  have hcount := card_filter_add_card_filter_not (s := range (2*K)) P
  rw [card_range] at hcount
  change K ≤ ((range (2*K)).filter P).card
  omega

private theorem weighted_half {α : Type} (S : Finset α) (K : ℕ) (hK : 0 < K)
    (P : ℕ → α → Prop) (F : α → ℝ) (hF : ∀ w ∈ S, 0 ≤ F w)
    (hc : ∀ w ∈ S, K ≤ ((range (2*K)).filter fun a => P a w).card)
    {B : ℝ} (hB : ∀ a < 2*K, (∑ w ∈ S.filter (P a), F w) ≤ B) :
    (∑ w ∈ S, F w) ≤ 2 * B := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  apply le_of_mul_le_mul_left _ hk
  calc
    _ = ∑ w ∈ S, (K:ℝ) * F w := mul_sum _ _ _
    _ ≤ ∑ w ∈ S, ∑ a ∈ range (2*K), if P a w then F w else 0 := by
      refine sum_le_sum ?_
      intro w hw
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc w hw) (hF w hw)
    _ = ∑ a ∈ range (2*K), ∑ w ∈ S, if P a w then F w else 0 := sum_comm
    _ ≤ ∑ _a ∈ range (2*K), B := by
      refine sum_le_sum ?_
      intro a ha
      rw [← sum_filter]
      exact hB a (mem_range.mp ha)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- Use a common bound for each fixed origin. The number of sparse
exceptions only affects the block length required by the room estimate. -/
theorem branches {r M n g L : ℕ}
    (hfit : 2*(2*M+1+1)*L + 23*(r+1)/29 + (g+1) ≤ n)
    (hL : 1 ≤ L)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hm : ∀ w ∈ S, (large (3^(r+1)) (b w) n).card ≤ M)
    (F : Word (2*n) → ℝ) (hF : ∀ w ∈ S, 0 ≤ F w)
    {B : ℝ} (hB : ∀ u : ℕ, u ≤ n → ∀ T ⊆ S,
      (∀ w ∈ T, Branch r g n u L (b w u) w b) → (∑ w ∈ T, F w) ≤ B) :
    (∑ w ∈ S, F w) ≤ 2 * B := by
  let K := 2*M+1+1
  let P := fun (a : ℕ) (w : Word (2*n)) => Branch r g n (a*L) L (b w (a*L)) w b
  refine weighted_half S K (by unfold K; omega) P F hF ?_ ?_
  · intro w hw
    have hnz := sparse_of_few_large (by positivity : 0 < (3:ℤ)^(r+1))
      (fun i _ => pc_le_two w i) (h w hw)
    have hK : (nz (m w) n).card ≤ K := by
      unfold K
      have := hm w hw
      omega
    exact many_origins (K := K) (L := L) (g := g) hfit hL w b
      (h w hw) (hb w hw) (hne w hw) hK
  · intro a ha
    have hu : a*L ≤ n := by
      have hh := Nat.mul_le_mul_right L ha.le
      unfold K at hh
      omega
    exact hB (a*L) hu (S.filter (P a)) (filter_subset _ _) (fun w hw => (mem_filter.mp hw).2)

end CollatzDeltaOne.Positive.TowardOne.Fan
end
