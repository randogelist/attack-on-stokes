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
      simp only [sum_const,card_range,smul_eq_mul,← mul_sum,mul_comm W,sum_mul]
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
  rw [← sum_filter_add_sum_filter_not S F,add_mul,two_mul (4^l)]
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
    if 100*x ≥ 37*D then 1 else if x ≥ 0 then 2 else if 100*x ≤ -(37*D) then 3 else 4

/-- The two outer intervals cost nine units, the middle ones cost one. -/
def price (a : Fin 5) : ℕ := if a = 0 then 0 else if a = 1 ∨ a = 3 then 9 else 1

def marked (D : ℤ) (b : ℕ → ℤ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, price (mark D (b j))

theorem marked_window {D : ℤ} {b : ℕ → ℤ} {n u k : ℕ} (h : u+k ≤ n) :
    marked D (fun i => b (u+i)) k ≤ marked D b n := by
  have he : marked D b (u+k) = marked D b u + marked D (fun i => b (u+i)) k := by
    unfold marked
    rw [sum_range_add]
  refine le_trans (show marked D (fun i => b (u+i)) k ≤ marked D b (u+k) by omega) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

def code (D : ℤ) (b : ℕ → ℤ) (g : ℕ) (j : Fin g) := mark D (b (j.val+1))

private theorem diameter {D x y : ℤ} (hD : 0 < D)
    (hx : 2*|x| ≤ D) (hy : 2*|y| ≤ D) (he : mark D x = mark D y) :
    10000 * |x-y| ≤ 2498*D := by
  have hx' : |x| = x ∨ |x| = -x := by
    rcases le_total 0 x with h|h
    · exact Or.inl (abs_of_nonneg h)
    · exact Or.inr (abs_of_nonpos h)
  have hy' : |y| = y ∨ |y| = -y := by
    rcases le_total 0 y with h|h
    · exact Or.inl (abs_of_nonneg h)
    · exact Or.inr (abs_of_nonpos h)
  unfold mark at he
  have h1 := le_abs_self x
  have h2 := neg_abs_le x
  have h3 := le_abs_self y
  have h4 := neg_abs_le y
  rw [← abs_of_pos (by decide : (0:ℤ) < 10000), ← abs_mul, abs_le]
  split_ifs at he <;> first | contradiction | omega

private def tags (g M : ℕ) : Finset (Fin g → Fin 5) :=
  univ.filter (fun f => (∑ i, price (f i)) ≤ M)

private theorem coded {D : ℤ} {b : ℕ → ℤ} {g M : ℕ}
    (hm : marked D b (g+1) ≤ M) : code D b g ∈ tags g M := by
  refine mem_filter.mpr ⟨mem_univ _, le_trans ?_ hm⟩
  unfold marked
  rw [sum_range_succ']
  have he : (∑ i : Fin g, price (code D b g i)) =
      ∑ i ∈ range g, price (mark D (b (i+1))) :=
    Fin.sum_univ_eq_sum_range (fun i => price (mark D (b (i+1)))) g
  rw [he]
  omega

theorem product_units {α : Type} (x : ℝ) (s : Finset α) (f : α → ℕ) :
    (∏ i ∈ s, x^(f i)) = x^(∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha,sum_insert ha,ih,pow_add]

theorem tags_bound (g M : ℕ) : ((tags g M).card : ℝ) ≤ (25/19)^M * (78/29)^g := by
  let w := fun a : Fin 5 => (19/25:ℝ)^(price a)
  have hw : ∑ a, w a = (1 + 2*(19/25) + 2*(19/25)^9) := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (19/25:ℝ)^0 + ((19/25:ℝ)^9 + ((19/25:ℝ)^1 + ((19/25:ℝ)^9 + (19/25:ℝ)^1))) = (1 + 2*(19/25) + 2*(19/25)^9)
    norm_num
  have hsum : (∑ f : Fin g → Fin 5, ∏ i, w (f i)) = ((1 + 2*(19/25) + 2*(19/25)^9):ℝ)^g := by
    rw [← Fintype.prod_sum (fun (_ : Fin g) (a : Fin 5) => w a)]
    simp only [hw,prod_const,card_univ,Fintype.card_fin]
  have hlow (f : Fin g → Fin 5) (hf : f ∈ tags g M) :
      (19/25:ℝ)^M ≤ ∏ i, w (f i) := by
    unfold w
    rw [product_units]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hf).2
  have h : ((tags g M).card : ℝ) * (19/25:ℝ)^M ≤ ((1 + 2*(19/25) + 2*(19/25)^9):ℝ)^g := by
    rw [← hsum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (tags g M))
      (fun f _ _ => prod_nonneg (fun i _ => by unfold w; positivity)))
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hlow
  have hl : (1 + 2*(19/25) + 2*(19/25)^9 : ℝ) ≤ 78/29 := by norm_num
  have he : (25/19:ℝ) = (19/25:ℝ)⁻¹ := by norm_num
  rw [he, inv_pow, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h.trans (pow_le_pow_left₀ (by positivity) hl g)

/-- Two very small starting phases with the same code have identical carries.
Their error can grow by at most a factor of three at each step. -/
private theorem decode {D : ℤ} {c : ℕ → ℕ} {b m b' m' : ℕ → ℤ} {g : ℕ}
    (hD : 0 < D) (hc : ∀ i < g, c i ≤ 2)
    (h : Chain D c b m g) (h' : Chain D c b' m' g)
    (hb : Centered D b g) (hb' : Centered D b' g)
    (he : code D b g = code D b' g)
    (h0 : 20000 * 3^g * |b 0 - b' 0| ≤ D) : ∀ i < g, m i = m' i := by
  have step (i : ℕ) (hi : i < g) (hl : 20000 * |b i - b' i| ≤ D) : m i = m' i := by
    have hd := diameter hD (hb (i+1) hi) (hb' (i+1) hi) (congrFun he ⟨i,hi⟩)
    have hu : (3:ℤ)^(c i) ≤ 9 := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (hc i hi)
    have hm : 20000 * |3^(c i) * (b i - b' i)| ≤ 9 * D := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < (3:ℤ)^(c i)),mul_left_comm]
      exact mul_le_mul hu hl (by positivity) (by decide)
    have eq : (m i - m' i) * D = 4*(b (i+1)-b' (i+1)) - 3^(c i)*(b i-b' i) := by
      linear_combination h' i hi - h i hi
    have h1 := le_abs_self (b (i+1)-b' (i+1))
    have h2 := neg_abs_le (b (i+1)-b' (i+1))
    have h3 := le_abs_self ((3:ℤ)^(c i)*(b i-b' i))
    have h4 := neg_abs_le ((3:ℤ)^(c i)*(b i-b' i))
    rcases lt_trichotomy (m i) (m' i) with hlt | hzero | hgt
    · have hneg := mul_le_mul_of_nonneg_right (show m i - m' i ≤ -1 by omega) hD.le
      omega
    · exact hzero
    · have hpos := mul_le_mul_of_nonneg_right (show 1 ≤ m i - m' i by omega) hD.le
      omega
  have track (i : ℕ) (hi : i ≤ g) :
      20000 * 3^(g-i) * |b i - b' i| ≤ D := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hp := ih (by omega)
      have hl : 20000 * |b i - b' i| ≤ D :=
        le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
          (by decide : (0:ℤ) ≤ 20000) (one_le_pow₀ (by decide : (1:ℤ) ≤ 3))) (abs_nonneg _)) hp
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
        have := abs_nonneg (b i - b' i)
        omega
      refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℤ) ≤ 20000*3^(g-(i+1)))).trans ?_
      rw [← mul_assoc, mul_assoc (20000:ℤ), ← pow_succ, show g-(i+1)+1 = g-i by omega]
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

def FitsPhase (D star : ℤ) (c : ℕ → ℕ) (g M p : ℕ) : Prop :=
  ∃ b m : ℕ → ℤ, Chain D c b m g ∧ b 0 = star*3^p ∧
    Centered D b g ∧ marked D b (g+1) ≤ M

private def tiny (D star : ℤ) (g p : ℕ) : Prop :=
  40000 * 3^g * |star * 3^p| ≤ D

private def Label (D star : ℤ) (c : ℕ → ℕ) (g : ℕ) :
    (Fin g → Fin 5) ⊕ ℕ → ℕ → Prop
  | .inl a, p => tiny D star g p ∧ ∃ b m : ℕ → ℤ, Chain D c b m g ∧
      b 0 = star*3^p ∧ Centered D b g ∧ code D b g = a
  | .inr a, p => ¬ tiny D star g p ∧ p % (g+10) = a

private theorem close_top {D star : ℤ} {g p q : ℕ} (h : 2*|star * 3^p| ≤ D)
    (ht : ¬ tiny D star g q) (hl : q < p) (he : p % (g+10) = q % (g+10)) : False := by
  have hh : q + (g+10) ≤ p := by
    have hp := Nat.mod_add_div p (g+10)
    have hq := Nat.mod_add_div q (g+10)
    rw [he] at hp
    have hlt : q/(g+10) < p/(g+10) := by
      by_contra hn
      have := Nat.mul_le_mul_left (g+10) (le_of_not_gt hn)
      omega
    have hu := Nat.mul_le_mul_left (g+10) (show q/(g+10)+1 ≤ p/(g+10) from hlt)
    rw [Nat.mul_succ] at hu
    omega
  apply ht
  have hh' : 40000 * (3:ℤ)^g ≤ 3^(p-q) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3)
      (show 10+g ≤ p-q by omega))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by decide) (by positivity)
  have heq : |star * 3^p| = 3^(p-q) * |star * 3^q| := by
    rw [show star * (3:ℤ)^p = 3^(p-q) * (star * 3^q) by
      rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hl.le],abs_mul,
      abs_of_pos (by positivity : 0 < (3:ℤ)^(p-q))]
  unfold tiny
  refine (mul_le_mul_of_nonneg_right hh' (abs_nonneg _)).trans ?_
  rw [← heq]
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by decide : (1:ℤ) ≤ 2)) h

private theorem same_label {D star : ℤ} {c : ℕ → ℕ} {g p q : ℕ}
    (hD : 0 < D) (hc : ∀ i < g, c i ≤ 2) (hg : 2 ≤ g) (hs : ¬ (4:ℤ) ∣ star)
    (a : (Fin g → Fin 5) ⊕ ℕ)
    (hp : Label D star c g a p) (hq : Label D star c g a q)
    (hb : 2*|star * 3^p| ≤ D) (hl : q < p) : 2^(2*g-3) ≤ p-q := by
  cases a with
  | inr a =>
    simp only [Label] at hp hq
    exact (close_top (g := g) hb hq.1 hl (hp.2.trans hq.2.symm)).elim
  | inl a =>
    simp only [Label] at hp hq
    obtain ⟨ht,b,m,h,h0,hc₁,he⟩ := hp
    obtain ⟨ht',b',m',h',h0',hc₂,he'⟩ := hq
    apply spacing hg hs hl
    rw [← h0,← h0']
    refine start_congruence h h' (decode hD hc h h' hc₁ hc₂ (he.trans he'.symm) ?_)
    rw [h0,h0']
    unfold tiny at ht ht'
    have hw := mul_le_mul_of_nonneg_left (abs_sub_le (star * (3:ℤ)^p) 0 (star * 3^q))
      (show 0 ≤ 20000 * (3:ℤ)^g by positivity)
    rw [sub_zero,zero_sub,abs_neg] at hw
    linarith only [ht,ht',hw]

def fraction (g M : ℕ) : ℝ :=
  ((25/19)^M * (78/29)^g + ((g+10 : ℕ):ℝ)) * (4 / ((2^(2*g-3):ℕ):ℝ))

/-- The suffix counts are fixed. Use one label for each sparse code.
At the top, at most g+10 additional labels handle all phases for
which the small initial error estimate would be invalid. -/
theorem phase_fraction {D star : ℤ} {c : ℕ → ℕ} {g M l : ℕ}
    (hD : 0 < D) (hc : ∀ i < g, c i ≤ 2) (hg : 2 ≤ g) (hs : ¬ (4:ℤ) ∣ star)
    (hl : (2^(2*g-3))^2 ≤ l)
    (S : Finset (Word (2*l))) (ha : ∀ w ∈ S, FitsPhase D star c g M (wt w)) :
    (S.card:ℝ) ≤ (4:ℝ)^l * fraction g M := by
  let W := (2:ℕ)^(2*g-3)
  have hw : 0 < W := by unfold W; positivity
  let U := (tags g M).disjSum (range (g+10))
  let P := fun a (w : Word (2*l)) => Label D star c g a (wt w)
  have cov : ∀ w ∈ S, ∃ a ∈ U, P a w := by
    intro w hw
    obtain ⟨b,m,h,h0,hb,hm⟩ := ha w hw
    by_cases ht : tiny D star g (wt w)
    · exact ⟨.inl (code D b g),inl_mem_disjSum.mpr (coded hm),ht,b,m,h,h0,hb,rfl⟩
    · exact ⟨.inr (wt w % (g+10)),inr_mem_disjSum.mpr (mem_range.mpr
        (Nat.mod_lt _ (by omega))),ht,rfl⟩
  have he : (U.card:ℝ) ≤ (25/19)^M * (78/29)^g + ((g+10:ℕ):ℝ) := by
    unfold U
    rw [card_disjSum,card_range,Nat.cast_add]
    exact add_le_add (tags_bound _ _) le_rfl
  have hd : (0:ℝ) < W := by exact_mod_cast hw
  refine le_trans (cover_card S U P (B := (4:ℝ)^l * (4 / (W:ℝ))) (by positivity) cov ?_) ?_
  · intro a _ T hT hh _ _
    let Q := T.image (fun w => wt w)
    have hsp : Spaced W Q := by
      intro p hp q hq hlt
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
      obtain ⟨b,m,h,h0,hb,_⟩ := ha w (hT hw)
      refine same_label hD hc hg hs a (hh w hw) (hh v hv) ?_ hlt
      rw [← h0]
      exact hb 0 (Nat.zero_le _)
    have hmass := spaced_mass hw hl Q hsp (by
      intro p hp
      obtain ⟨w,_,rfl⟩ := mem_image.mp hp
      exact wt_le w)
    have hsub : T ⊆ Q.biUnion (CollatzUniformPrefixBound.slice (2*l)) := by
      intro w hw
      exact mem_biUnion.mpr ⟨wt w,mem_image_of_mem _ hw,(mem_slice w).mpr rfl⟩
    have hc' : T.card ≤ ∑ j ∈ Q, (CollatzUniformPrefixBound.slice (2*l) j).card :=
      (card_le_card hsub).trans (by apply card_biUnion_le)
    simp only [slice_card] at hc'
    rw [← mul_div_assoc,le_div_iff₀ hd,mul_comm ((4:ℝ)^l)]
    exact_mod_cast (Nat.mul_le_mul_right W hc').trans hmass
  · rw [fraction,mul_left_comm ((4:ℝ)^l)]
    exact mul_le_mul_of_nonneg_right he (by positivity)

end CollatzDeltaOne.Positive.TowardOne.Window
end
