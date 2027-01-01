import CollatzDeltaOne.Positive.Windows.Peak.Origins

/-!
Partition the phase indices into blocks of length L+1. Both endpoints
of each of the L transitions lie in the same block. A bad block must
therefore contain a large phase, and no phase can spoil two blocks.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Eighth
open CollatzDeltaOne.Positive.TowardOne CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem many_origins {r n g K L : ℕ}
    (hfit : 14*K*(L+1) + 23*(r+1)/29 + (g+1) ≤ n)
    (w : Word (2*n)) (b : Word (2*n) → ℕ → ℤ) {m : ℕ → ℤ}
    (h : Chain (3^(r+1)) (pc w) (b w) m n)
    (hb : Centered (3^(r+1)) (b w) n) (hne : ∀ i ≤ n, b w i ≠ 0)
    (hk : (large (3^(r+1)) (b w) n).card ≤ K) :
    13*K ≤ ((range (14*K)).filter fun a => Branch r g n (a*(L+1)) L (b w (a*(L+1))) w b).card := by
  let P := fun a : ℕ => Branch r g n (a*(L+1)) L (b w (a*(L+1))) w b
  have hs : ((range (14*K)).filter fun a => ¬ P a) ⊆ (large (3^(r+1)) (b w) n).image (fun i => i/(L+1)) := by
    intro a ha
    obtain ⟨ha,hbad⟩ := mem_filter.mp ha
    have ha' : a+1 ≤ 14*K := mem_range.mp ha
    have h1 := Nat.mul_le_mul_right (L+1) ha'
    rw [Nat.succ_mul] at h1
    have hne' := hne (a*(L+1)) (by omega)
    have hlen := Window.depth_room hne' (hb (a*(L+1)) (by omega))
    by_contra hout
    apply hbad
    refine Peak.Origins.branch_origin (r := r) (u := a*(L+1)) (g := g) (L := L) w b h hb hne'
      (by omega) (by omega) ?_
    intro i hi
    have small (j : ℕ) (hj : j ≤ L) : 14 * |b w (a*(L+1)+j)| < (3:ℤ)^(r+1) := by
      by_contra! hbig
      have he : (a*(L+1)+j)/(L+1) = a := by
        rw [mul_comm a (L+1), Nat.mul_add_div (by omega : 0 < L+1),
          Nat.div_eq_of_lt (by omega : j < L+1), add_zero]
      exact hout (mem_image.mpr
        ⟨a*(L+1)+j, mem_filter.mpr ⟨mem_range.mpr (by omega), hbig⟩, he⟩)
    refine small_zero (by positivity : 0 < (3:ℤ)^(r+1))
      (fun j _ => pc_le_two w j) h (a*(L+1)+i) (by omega) (small i hi.le) ?_
    rw [Nat.add_assoc]
    exact small (i+1) hi
  have hh := (card_le_card hs).trans (card_image_le.trans hk)
  have hcount := card_filter_add_card_filter_not (s := range (14*K)) P
  rw [card_range] at hcount
  change 13*K ≤ ((range (14*K)).filter P).card
  omega

theorem branches {r M n g L : ℕ}
    (hfit : 14*M*(L+1) + 23*(r+1)/29 + (g+1) ≤ n)
    (hM : 0 < M)
    (S : Finset (Word (2*n))) (b m : Word (2*n) → ℕ → ℤ)
    (h : ∀ w ∈ S, Chain (3^(r+1)) (pc w) (b w) (m w) n)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) n)
    (hne : ∀ w ∈ S, ∀ i ≤ n, b w i ≠ 0)
    (hm : ∀ w ∈ S, (large (3^(r+1)) (b w) n).card ≤ M)
    (F : Word (2*n) → ℝ) (hF : ∀ w ∈ S, 0 ≤ F w)
    {B : ℝ} (hB : ∀ u : ℕ, u ≤ n → ∀ T ⊆ S,
      (∀ w ∈ T, Branch r g n u L (b w u) w b) → (∑ w ∈ T, F w) ≤ B) :
    (∑ w ∈ S, F w) ≤ (14/13) * B := by
  let P := fun (a : ℕ) (w : Word (2*n)) => Branch r g n (a*(L+1)) L (b w (a*(L+1))) w b
  refine Peak.Origins.weighted_average S M hM P F hF ?_ ?_
  · intro w hw
    exact many_origins (K := M) (L := L) (g := g) hfit w b
      (h w hw) (hb w hw) (hne w hw) (hm w hw)
  · intro a ha
    have hu : a*(L+1) ≤ n := by
      have hh := Nat.mul_le_mul_right (L+1) ha.le
      omega
    exact hB (a*(L+1)) hu (S.filter (P a)) (filter_subset _ _) (fun w hw => (mem_filter.mp hw).2)

end CollatzDeltaOne.Positive.Windows.Eighth
end
