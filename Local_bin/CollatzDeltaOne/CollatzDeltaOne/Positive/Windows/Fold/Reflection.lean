import CollatzDeltaOne.Positive.Windows.Fold.Weights

/-!
Double the tiny part of the window by reflection. Cosines are even,
while opposite signs can never coincide modulo 16. Thus each terminal
class projects injectively to the original words. Modulo 4 there are
at most two classes, and just one for an even starting coefficient.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Fold
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open CollatzDeltaOne.Positive.TowardOne.Fan
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

private def reflect (s : Bool) (x : ℤ) := if s then -x else x

private theorem abs_reflect (s : Bool) (x : ℤ) : |reflect s x| = |x| := by
  cases s <;> simp [reflect]

private theorem factor_reflect (D : ℤ) (c : ℕ) (s : Bool) (x : ℤ) :
    factor D c (reflect s x) = factor D c x := by
  cases s <;> simp [reflect, factor, CollatzDeltaOne.Positive.TowardOne.Fan.weight, mul_neg, neg_div, Real.cos_neg]

private theorem residues (a : ℤ) (p : ℕ) :
    (a*3^p)%16 = a%16 ∨ (a*3^p)%16 = (a*3)%16 ∨
    (a*3^p)%16 = (a*9)%16 ∨ (a*3^p)%16 = (a*27)%16 := by
  have he : (a*3^p)%16 = (a*3^(p%4))%16 := initial_residue a p
  have hp := Nat.mod_lt p (by decide : 0 < 4)
  rw [he]
  interval_cases p%4 <;> norm_num

private theorem no_opposite {a : ℤ} (ha : ¬ (4:ℤ) ∣ a) (p q : ℕ) :
    ¬ (16:ℤ) ∣ a*3^p + a*3^q := by
  have hp := residues a p
  have hq := residues a q
  omega

private theorem same_sign {a : ℤ} (ha : ¬ (4:ℤ) ∣ a) {p q g : ℕ}
    (hg : 2 ≤ g) {x y : Bool}
    (h : reflect x (a*3^p) % (4:ℤ)^g = reflect y (a*3^q) % (4:ℤ)^g) :
    x = y ∧ a*3^p % (4:ℤ)^g = a*3^q % (4:ℤ)^g := by
  have hd := Int.modEq_iff_dvd.mp (show reflect x (a*3^p) ≡ reflect y (a*3^q)
    [ZMOD (4:ℤ)^g] from h)
  have he : (16:ℤ) ∣ reflect y (a*3^q) - reflect x (a*3^p) :=
    (pow_dvd_pow (4:ℤ) hg).trans hd
  have hn := no_opposite ha p q
  cases x <;> cases y
  · exact ⟨rfl,h⟩
  · simp only [reflect, if_true, Bool.false_eq_true, if_false] at he
    omega
  · simp only [reflect, if_true, Bool.false_eq_true, if_false] at he
    omega
  · refine ⟨rfl, ?_⟩
    change -(a*3^p) ≡ -(a*3^q) [ZMOD (4:ℤ)^g] at h
    change a*3^p ≡ a*3^q [ZMOD (4:ℤ)^g]
    simpa only [neg_neg] using h.neg

def roots (a : ℤ) : Finset ℤ := if (2:ℤ) ∣ a then {2} else {1,3}

private theorem root_mem {a : ℤ} (ha : ¬ (4:ℤ) ∣ a) (p : ℕ) (s : Bool) :
    reflect s (a*3^p) % (4:ℤ)^1 ∈ roots a := by
  have hp := residues a p
  unfold roots
  split <;> cases s <;> simp [reflect] <;> omega

private theorem first_factor {r g : ℕ} {c : ℕ → ℕ} {b m : ℕ → ℤ}
    (hc : ∀ i < g, c i ≤ 2) (hg : 2 ≤ g)
    (h : Chain (3^(r+1)) c b m g) (hb : Centered (3^(r+1)) b g)
    (ht : 40000 * 3^(2*g) * |b 0| ≤ (3:ℤ)^(r+1))
    (h0 : ¬ (4:ℤ) ∣ b 0) : factor (3^(r+1)) (c 1) (b 1) ≤ first (c 1) := by
  have hz : Chain (3^(r+1)) c (fun _ => 0) (fun _ => 0) g := by intro i hi; simp
  have hi : key 1 b ≠ key 1 (fun _ => 0) := by simp [key] <;> omega
  have hh := separate hc (show 0 < g by omega) h hz ht (by simp <;> positivity)
    (by simp [key]) hi
  rw [sub_zero] at hh
  unfold factor first
  split
  · exact quarter_weight (by positivity) (hb 1 (by omega)) hh
  · exact le_rfl

theorem reflected_middle {α : Type} {r g l : ℕ} {star : ℤ} {c : ℕ → ℕ}
    (hc : ∀ i < g, c i ≤ 2) (hg : 2 ≤ g)
    (hs : ¬ (4:ℤ) ∣ star) (W : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hgap : ∀ {p q : ℕ}, q < p → (4:ℤ)^g ∣ star*3^p - star*3^q → W ≤ p-q)
    (hcard : ∀ (T : Finset α) (u : α → Word (2*l)), Set.InjOn u ↑T →
      (∀ w ∈ T, ∀ v ∈ T, wt (u v) < wt (u w) → W ≤ wt (u w) - wt (u v)) →
      (T.card : ℝ) ≤ B)
    (S : Finset α) (u : α → Word (2*l)) (hin : Set.InjOn u ↑S) (b m : α → ℕ → ℤ)
    (h : ∀ w ∈ S, Chain (3^(r+1)) c (b w) (m w) g)
    (hb : ∀ w ∈ S, Centered (3^(r+1)) (b w) g)
    (h0 : ∀ w ∈ S, b w 0 = star * 3^(wt (u w)))
    (F : α → ℝ) (hf : ∀ w ∈ S, F w ≤ 1)
    (hw : ∀ w ∈ S, F w ≤ ∏ i ∈ range g, factor (3^(r+1)) (c (i+1)) (b w (i+1))) :
    (∑ w ∈ S, F w) ≤ B *
      (((((roots star).card:ℝ)/2) * (charge g).value c) + ((2*g+10:ℕ):ℝ)) := by
  let D := (3:ℤ)^(r+1)
  let P := fun w => tiny D star (2*g) (wt (u w))
  let U := S.filter P
  let V := S.filter (fun w => ¬ P w)
  have hu : U ⊆ S := filter_subset _ _
  have hv : V ⊆ S := filter_subset _ _
  have leaf : ∀ T ⊆ U, (∀ w ∈ T, ∀ v ∈ T, key g (b w) = key g (b v)) →
      (T.card : ℝ) ≤ B := by
    intro T ht he
    refine hcard T u (hin.mono (show (↑T : Set α) ⊆ ↑S from ht.trans hu)) ?_
    intro w hw v hv hlt
    apply hgap hlt
    rw [← h0 w (hu (ht hw)), ← h0 v (hu (ht hv))]
    exact Int.modEq_iff_dvd.mp (show b v 0 ≡ b w 0 [ZMOD (4:ℤ)^g] from he v hv w hw)
  have ht : ∀ w ∈ U, 40000 * 3^(2*g) * |b w 0| ≤ (3:ℤ)^(r+1) := by
    intro w hw
    rw [h0 w (hu hw)]
    exact (mem_filter.mp hw).2
  let R := U ×ˢ (univ : Finset Bool)
  let x := fun (a : α × Bool) i => reflect a.2 (b a.1 i)
  let y := fun (a : α × Bool) i => reflect a.2 (m a.1 i)
  have mem {a : α × Bool} (ha : a ∈ R) : a.1 ∈ U := (mem_product.mp ha).1
  have hx : ∀ a ∈ R, Chain (3^(r+1)) c (x a) (y a) g := by
    intro a ha i hi
    have hh := h a.1 (hu (mem ha)) i hi
    unfold x y reflect
    split
    · rw [mul_neg, hh]; ring
    · exact hh
  have hc' : ∀ a ∈ R, Centered (3^(r+1)) (x a) g := by
    intro a ha i hi
    rw [show x a i = reflect a.2 (b a.1 i) by rfl, abs_reflect]
    exact hb a.1 (hu (mem ha)) i hi
  have ht' : ∀ a ∈ R, 40000 * 3^(2*g) * |x a 0| ≤ (3:ℤ)^(r+1) := by
    intro a ha
    unfold x
    rw [abs_reflect]
    exact ht a.1 (mem ha)
  have leaf' : ∀ T ⊆ R, (∀ a ∈ T, ∀ v ∈ T, key g (x a) = key g (x v)) →
      (T.card : ℝ) ≤ B := by
    intro T hT he
    have both (a : α × Bool) (ha : a ∈ T) (v : α × Bool) (hv : v ∈ T) :
        a.2 = v.2 ∧ key g (b a.1) = key g (b v.1) := by
      have hh := he a ha v hv
      simp only [key, x] at hh
      unfold key
      rw [h0 a.1 (hu (mem (hT ha))), h0 v.1 (hu (mem (hT hv)))] at hh ⊢
      exact same_sign hs hg hh
    have hinj : Set.InjOn Prod.fst (↑T : Set (α × Bool)) :=
      fun a ha v hv heq => Prod.ext heq (both a ha v hv).1
    rw [← card_image_of_injOn hinj]
    refine leaf _ ?_ ?_
    · intro w hw
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
      exact mem (hT ha)
    · intro w hw v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact (both a ha z hz).2
  have hroot (a : α × Bool) (ha : a ∈ R) : key 1 (x a) ∈ roots star := by
    simp only [key, x]
    rw [h0 a.1 (hu (mem ha))]
    exact root_mem hs _ _
  let A := fun a i => factor ((3:ℤ)^(r+1)) (c (i+1)) (x a (i+1))
  have keep (a : α × Bool) (ha : a ∈ R) :
      F a.1 ≤ first (c 1) * ∏ i ∈ range (g-1), A a (1+i) := by
    have hh : F a.1 ≤ ∏ i ∈ range g, A a i := by
      simpa only [A, x, factor_reflect] using hw a.1 (hu (mem ha))
    have hne : ¬ (4:ℤ) ∣ x a 0 := by
      have hh := hroot a ha
      unfold key roots at hh
      split at hh <;> simp only [pow_one, mem_insert, mem_singleton] at hh <;> omega
    have hfirst : A a 0 ≤ first (c 1) := first_factor hc hg (hx a ha) (hc' a ha) (ht' a ha) hne
    refine hh.trans ?_
    have he := prod_range_add (A a) 1 (g-1)
    rw [Nat.add_sub_of_le (by omega : 1 ≤ g), prod_range_one] at he
    rw [he]
    exact mul_le_mul_of_nonneg_right hfirst (Finset.prod_nonneg (fun _ _ => factor_nonneg _ _ _))
  have h1 : (∑ w ∈ U, F w) ≤ B * ((((roots star).card:ℝ)/2) * (charge g).value c) := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    calc
      _ = ∑ a ∈ R, F a.1 := by
        unfold R
        rw [sum_product]
        simp [← mul_sum, two_mul, sum_add_distrib]
      _ = ∑ z ∈ roots star, ∑ a ∈ R.filter (fun a => key 1 (x a) = z), F a.1 :=
        regroup R (roots star) (fun a => key 1 (x a)) hroot _
      _ ≤ ∑ _z ∈ roots star, first (c 1) * (B * ∏ i ∈ range (g-1), toll (c (1+i+1))) := by
        refine sum_le_sum ?_
        intro z _
        let T := R.filter (fun a => key 1 (x a) = z)
        have hT : T ⊆ R := filter_subset _ _
        have hh := tight_tree hc R x y hx hc' ht' hB leaf' (g-1) 1 (Nat.add_sub_of_le (by omega))
          T hT (fun a ha v hv => (mem_filter.mp ha).2.trans (mem_filter.mp hv).2.symm)
        refine (sum_le_sum (s := T) (fun a ha => keep a (hT ha))).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hh (first_nonneg _)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        simp only [charge]
        ring
  have h2 : (V.card:ℝ) ≤ ((2*g+10:ℕ):ℝ) * B := by
    let J := 2*g+10
    let Q := fun a w => wt (u w) % J = a
    have hcov : ∀ w ∈ V, ∃ a ∈ range J, Q a w := fun w _ =>
      ⟨_,mem_range.mpr (Nat.mod_lt (wt (u w)) (show 0 < J by unfold J; omega)),rfl⟩
    change (V.card:ℝ) ≤ (J:ℝ) * B
    rw [← card_range J]
    refine cover_card V (range J) Q hB hcov ?_
    intro a _ T ht' he _ _
    refine hcard T u (hin.mono (show (↑T : Set α) ⊆ ↑S from ht'.trans hv)) ?_
    intro w hw v hv' hlt
    have hc' := hb w (hv (ht' hw)) 0 (Nat.zero_le _)
    rw [h0 w (hv (ht' hw))] at hc'
    exact (close_top (g := 2*g) hc' (mem_filter.mp (ht' hv')).2 hlt
      ((he w hw).trans (he v hv').symm)).elim
  rw [← sum_filter_add_sum_filter_not S P F, mul_add]
  refine add_le_add h1 ?_
  calc
    _ ≤ ∑ _w ∈ V, (1:ℝ) := sum_le_sum (fun w hw => hf w (hv hw))
    _ = (V.card:ℝ) := by simp
    _ ≤ _ := h2.trans_eq (mul_comm _ _)

end CollatzDeltaOne.Positive.Windows.Fold
end
