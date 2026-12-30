import CollatzUniformPrefixBound.Spine.CarryWords

/-!
For counts separated by W, translate each count towards the mode W times.
On either side of the mode the translates are disjoint. Only one count
per side can be close enough to the mode to require the atom bound.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Window
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Spaced (W : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, q < p → W ≤ p-q

private theorem left_tail {l W : ℕ} (S : Finset ℕ) (hs : Spaced W S)
    (hl : ∀ p ∈ S, p+W ≤ l) :
    (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ 4^l := by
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
  have hsub : U.image f ⊆ range (2*l+1) := by
    intro a ha
    obtain ⟨⟨p,i⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hp,hi⟩ := mem_product.mp h
    have h1 := hl p hp
    have h2 : i < W := mem_range.mp hi
    exact mem_range.mpr (show p+i < 2*l+1 by omega)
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
      simp only [sum_const,card_range,smul_eq_mul,← mul_sum,mul_comm W]
    _ ≤ ∑ a ∈ U, Nat.choose (2*l) (f a) := by
      refine sum_le_sum ?_
      rintro ⟨p,i⟩ h
      obtain ⟨hp,hi⟩ := mem_product.mp h
      have h1 := hl p hp
      have h2 : i < W := mem_range.mp hi
      exact hmon p i (by omega)
    _ = ∑ k ∈ U.image f, Nat.choose (2*l) k := (sum_image hinj).symm
    _ ≤ ∑ k ∈ range (2*l+1), Nat.choose (2*l) k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = 4^l := by rw [Nat.sum_range_choose,pow_mul] <;> norm_num

private theorem left_side {l W : ℕ} (hw : 0 < W) (hw' : W^2 ≤ l)
    (S : Finset ℕ) (hs : Spaced W S) (hl : ∀ p ∈ S, p ≤ l) :
    (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ 2 * 4^l := by
  let F := fun p : ℕ => p+W ≤ l
  have hf := left_tail (l := l) (S.filter F)
    (fun p hp q hq => hs p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
    (fun _ hp => (mem_filter.mp hp).2)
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
  have ha (p : ℕ) : Nat.choose (2*l) p * W ≤ 4^l := by
    have hm : (W:ℝ) ≤ Real.sqrt ((l:ℝ)+1) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast hw'.trans (Nat.le_succ l)
    have h := slice_atom l p
    rw [slice_card] at h
    have hu := (le_div_iff₀ (by positivity : 0 < Real.sqrt ((l:ℝ)+1))).mp
      h
    exact_mod_cast (mul_le_mul_of_nonneg_left hm
      (Nat.cast_nonneg (α := ℝ) (Nat.choose (2*l) p))).trans hu
  have hnear : (∑ p ∈ N, Nat.choose (2*l) p) * W ≤ 4^l := by
    rw [sum_mul]
    refine (sum_le_sum (s := N) (fun p _ => ha p)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hn).trans_eq (one_mul _)
  rw [← sum_filter_add_sum_filter_not S F,add_mul,two_mul]
  exact Nat.add_le_add hf hnear

theorem spaced_mass {l W : ℕ} (hw : 0 < W) (hw' : W^2 ≤ l)
    (S : Finset ℕ) (hs : Spaced W S) (hl : ∀ p ∈ S, p ≤ 2*l) :
    (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ 4 * 4^l := by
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
  have hleft := left_side hw hw' (S.filter F)
    (fun p hp q hq => hs p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have hright := left_side hw hw' (U.image f) hr (by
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
  rw [← sum_filter_add_sum_filter_not S F,add_mul]
  exact (Nat.add_le_add hleft hright).trans_eq (by ring)

/-- Distinguish four outer intervals and one central interval. -/
def mark (D x : ℤ) : Fin 5 :=
  if 10000*|x| < 1249*D then 0 else
    if 3*x ≥ D then 1 else if x ≥ 0 then 2 else if 3*x ≤ -D then 3 else 4

def marked (D : ℤ) (b : ℕ → ℤ) (n : ℕ) :=
  (range n).filter (fun j => 1249*D ≤ 10000*|b j|)

def code (D : ℤ) (b : ℕ → ℤ) (g : ℕ) (j : Fin g) := mark D (b (j.val+1))

private theorem diameter {D x y : ℤ} (hD : 0 < D)
    (hx : 2*|x| ≤ D) (hy : 2*|y| ≤ D) (he : mark D x = mark D y) :
    10000 * |x-y| ≤ 2498*D := by
  unfold mark at he
  split_ifs at he <;> first | contradiction | omega

private def tags (g M : ℕ) : Finset (Fin g → Fin 5) :=
  univ.filter (fun f => (univ.filter fun i => f i ≠ 0).card ≤ M)

private theorem coded {D : ℤ} {b : ℕ → ℤ} {g M : ℕ}
    (hm : (marked D b (g+1)).card ≤ M) : code D b g ∈ tags g M := by
  refine mem_filter.mpr ⟨mem_univ _, le_trans ?_ hm⟩
  apply card_le_card_of_injOn (fun i : Fin g => i.val+1)
  · intro i hi
    have h := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ i.isLt), ?_⟩
    exact le_of_not_gt (fun hn => h (if_pos hn))
  · intro i _ j _ he
    exact Fin.ext (Nat.succ.inj he)

theorem tags_bound (g M : ℕ) : ((tags g M).card : ℝ) ≤ 8^M * (3/2)^g := by
  let w := fun a : Fin 5 => if a ≠ 0 then (1/8:ℝ) else 1
  have hw : ∑ a, w a = 3/2 := by norm_num [w,Fin.sum_univ_succ]
  have hsum : (∑ f : Fin g → Fin 5, ∏ i, w (f i)) = (3/2:ℝ)^g := by
    rw [← Fintype.prod_sum (fun (_ : Fin g) (a : Fin 5) => w a)]
    simp [hw]
  have hlow (f : Fin g → Fin 5) (hf : f ∈ tags g M) :
      (1/8:ℝ)^M ≤ ∏ i, w (f i) := by
    unfold w
    rw [← prod_filter, prod_const]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hf).2
  have h : ((tags g M).card : ℝ) * (1/8:ℝ)^M ≤ (3/2:ℝ)^g := by
    rw [← hsum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (tags g M))
      (fun f _ _ => prod_nonneg (fun i _ => by unfold w; split <;> norm_num)))
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hlow
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm] at h
  exact h

/-- Two very small starting phases with the same code have identical carries.
Their error can grow by at most a factor of three at each step. -/
private theorem decode {D : ℤ} {c : ℕ → ℕ} {b m b' m' : ℕ → ℤ} {g : ℕ}
    (hD : 0 < D) (hc : ∀ i < g, c i ≤ 2)
    (h : Chain D c b m g) (h' : Chain D c b' m' g)
    (hb : Centered D b g) (hb' : Centered D b' g)
    (he : code D b g = code D b' g)
    (h0 : 10000 * 3^g * |b 0 - b' 0| ≤ D) : ∀ i < g, m i = m' i := by
  have step (i : ℕ) (hi : i < g) (hl : 10000 * |b i - b' i| ≤ D) : m i = m' i := by
    have hd := diameter hD (hb (i+1) hi) (hb' (i+1) hi) (congrFun he ⟨i,hi⟩)
    have hu : (3:ℤ)^(c i) ≤ 9 := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (hc i hi)
    have hm : 10000 * |3^(c i) * (b i - b' i)| ≤ 9 * D := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < (3:ℤ)^(c i)),mul_left_comm]
      exact mul_le_mul hu hl (by positivity) (by decide)
    have eq : (m i - m' i) * D = 4*(b (i+1)-b' (i+1)) - 3^(c i)*(b i-b' i) := by
      linear_combination h' i hi - h i hi
    rcases lt_trichotomy (m i) (m' i) with hlt | hzero | hgt
    · have hneg := mul_le_mul_of_nonneg_right (show m i - m' i ≤ -1 by omega) hD.le
      omega
    · exact hzero
    · have hpos := mul_le_mul_of_nonneg_right (show 1 ≤ m i - m' i by omega) hD.le
      omega
  have track (i : ℕ) (hi : i ≤ g) :
      10000 * 3^(g-i) * |b i - b' i| ≤ D := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hp := ih (by omega)
      have hl : 10000 * |b i - b' i| ≤ D :=
        le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
          (by decide : (0:ℤ) ≤ 10000) (one_le_pow₀ (by decide : (1:ℤ) ≤ 3))) (abs_nonneg _)) hp
      have hh := step i hi hl
      have eq : 4*(b (i+1)-b' (i+1)) = 3^(c i)*(b i-b' i) := by
        rw [mul_sub,h i hi,h' i hi,hh]
        ring
      have hu : (3:ℤ)^(c i) ≤ 9 := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (hc i hi)
      have ha := congrArg abs eq
      rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<4),
        abs_of_pos (by positivity : 0 < (3:ℤ)^(c i))] at ha
      have hs : |b (i+1)-b' (i+1)| ≤ 3 * |b i - b' i| := by
        have := mul_le_mul_of_nonneg_right hu (abs_nonneg (b i - b' i))
        omega
      refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℤ) ≤ 10000*3^(g-(i+1)))).trans ?_
      rw [← mul_assoc, mul_assoc (10000:ℤ), ← pow_succ, show g-(i+1)+1 = g-i by omega]
      exact hp
  intro i hi
  refine step i hi (le_trans ?_ (track i hi.le))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by decide)
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 3))) (abs_nonneg _)

private theorem spacing {g p q : ℕ} {b : ℤ} (hg : 2 ≤ g) (hb : ¬ (4:ℤ) ∣ b)
    (hle : q < p) (h : (4:ℤ)^g ∣ b*3^p - b*3^q) : 2^(2*g-3) ≤ p-q := by
  have he : b*3^p - b*3^q = 3^q * (b*(3^(p-q)-1)) := by
    have heq : (3:ℤ)^p = 3^q * 3^(p-q) := by rw [← pow_add, Nat.add_sub_of_le hle.le]
    rw [heq]
    ring
  rw [he, four_eq] at h
  have ht := cancel_odd (odd_three q) h
  rw [show 2*g = (2*g-1)+1 by omega] at ht
  have ht' := cancel_star hb ht
  have horder := order_two (2*g-4) (p-q)
  rw [show 2*g-4+3 = 2*g-1 by omega, show 2*g-4+1 = 2*g-3 by omega] at horder
  have hdiv := horder.mp ht'
  exact Nat.le_of_dvd (by omega) hdiv

end CollatzDeltaOne.Positive.TowardOne.Window
end
