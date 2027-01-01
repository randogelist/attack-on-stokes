import CollatzDeltaOne.Positive.Windows.Adaptive.Moments

/-!
When a row has room for twice the usual energy cost, use half of the
available spacing. This reduces the cutoff by two bits for that row.
The remaining rows use Adaptive.advance with the full spacing.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined
open CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open CollatzDeltaOne.Positive.Trimmed.Optimized
open Filter Topology
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Effective


open Dyadic (model block total_card)

private theorem fibre {l g : ℕ} (hg : 3 ≤ g) (hl : (2^(2*g-4))^2+2 ≤ 4*l)
    (S : Finset ℕ) (hs : Spaced (2^(2*g-4)) S) :
    (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)) * 2^(2*g) ≤ 24*4^l := by
  have he : ∃ r : ℕ, 2^(2*g-4) = 2*r := by
    refine ⟨2^(2*g-5), ?_⟩
    rw [← pow_succ', show 2*g-5+1 = 2*g-4 by omega]
  have h := Quadratic.mass he (by decide : 2 ≤ 2) (by omega : (2+1)*((2^(2*g-4))^2+2) ≤ 12*l) S hs
  have hc : 2*(∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ))*2^(2*g-4) ≤ (2+1)*4^l := by
    simp only [slice_card]
    exact_mod_cast h
  have h2 : (2:ℝ)^(2*g) = 2^(2*g-4)*16 := by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [h2]
  linarith only [hc]

private theorem energy {l g : ℕ} (hg : 3 ≤ g) (hl : (2^(2*g-4))^2+2 ≤ 4*l)
    (S : Finset ℕ) (f : ℕ → ZMod (2^(2*g)))
    (hstep : ∀ p : ℕ, f p = f 0 * 3^p)
    (hne : ¬ (4:ℤ) ∣ ((f 0).val:ℤ))
    (hs : ∀ p q : ℕ, q < p → f p = f q → 2^(2*g-3) ≤ p-q) (k : ℕ) :
    (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) * ‖model (2*g) (f p) k‖^2) ≤
      6*4^l*((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*g))
  rw [regroup S (S.image f) f (fun p hp => mem_image_of_mem f hp), sum_mul]
  calc
    _ ≤ 24*4^l * ∑ u ∈ S.image f, ‖model (2*g) u k‖^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro u _
      let T := S.filter fun p => f p = u
      have hh := fibre hg hl T (fun p hp q hq hlt =>
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*g-4 ≤ 2*g-3)).trans
          (hs p q hlt (((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm)))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg ‖model (2*g) u k‖))
      rw [mul_right_comm _ ((2:ℝ)^(2*g)) (‖model (2*g) u k‖^2)]
      conv_rhs => lhs; rw [sum_mul]
      refine le_of_eq (congrArg (fun x : ℝ => x*2^(2*g)) (sum_congr rfl ?_))
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (Adaptive.restricted (by omega : 2 ≤ g) f hstep hne S k)
        (by positivity : (0:ℝ) ≤ 6*4^l)
      linarith only [hh]

private theorem young {d : ℕ} {M y : ℝ} (hd : (25/4)*((d:ℝ)+1)*M^2 ≤ 2^d) :
    M*y ≤ 2^d/(2*((d:ℝ)+1)) + y^2/(25/2) := by
  have hh : (25/8)*M^2 ≤ 2^d/(2*((d:ℝ)+1)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hd])
  linarith only [hh,sq_nonneg (25*M-4*y)]

theorem average {h l g : ℕ} {M : ℝ}
    (hg : 3 ≤ g) (hl : (2^(2*g-4))^2+2 ≤ 4*l)
    (hM : 0 < M) (hmax : M ≤ 5^8) (hd : (25/4)*(((2*g:ℕ):ℝ)+1)*M^2 ≤ 2^(2*g))
    (S : Finset ℕ) (hS : S ⊆ range (2*l+1))
    (u : ℕ → Res h) (f : ℕ → ZMod (2^(2*g)))
    (hstep : ∀ p : ℕ, f p = f 0 * 3^p)
    (hne : ¬ (4:ℤ) ∣ ((f 0).val:ℤ))
    (hs : ∀ p q : ℕ, q < p → f p = f q → 2^(2*g-3) ≤ p-q)
    (ha : ∀ p ∈ S, ∀ k : ℕ, ‖block h (u p) (2*g) k‖ ≤
      ‖model (2*g) (f p) k‖ + ((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ)/2^40) :
    M * (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) *
      ∑ k ∈ range (2*g+1), ‖block h (u p) (2*g) k‖) ≤
      (99/100) * (2:ℝ)^(2*l) * 2^(2*g) := by
  let V := (2:ℝ)^(2*g)
  let A := V / (2*(((2*g:ℕ):ℝ)+1))
  let w := fun p => ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)
  let c := fun k => ((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ)
  have hw : (∑ p ∈ S, w p) ≤ 4^l := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*l) p).card)).trans_eq ?_
    rw [total_card, pow_mul, show (2:ℝ)^2=4 by norm_num]
  have one (k : ℕ) : M * (∑ p ∈ S, w p * ‖block h (u p) (2*g) k‖) ≤
      4^l * (A + c k/1000) + 6*4^l*c k/(25/2) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ S, (w p * (A + c k/1000) +
          w p * ‖model (2*g) (f p) k‖^2/(25/2)) := by
        apply sum_le_sum
        intro p hp
        have h1 := mul_le_mul_of_nonneg_left (ha p hp k) hM.le
        have h2 := young (y := ‖model (2*g) (f p) k‖) hd
        have h3 := mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*g) k).card : 0 ≤ c k)
        have h4 : M * ‖block h (u p) (2*g) k‖ ≤
            A + c k/1000 + ‖model (2*g) (f p) k‖^2/(25/2) := by
          unfold A V
          unfold c at h3 ⊢
          linarith only [h1,h2,h3, Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*g) k).card]
        rw [mul_left_comm]
        exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*l) p).card : 0 ≤ w p)).trans_eq (by ring)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_div]
        exact add_le_add (mul_le_mul_of_nonneg_right hw (add_nonneg
          (by unfold A V; positivity : 0 ≤ A) (div_nonneg (Nat.cast_nonneg
            (CollatzUniformPrefixBound.slice (2*g) k).card) (by norm_num))))
          (div_le_div_of_nonneg_right (energy hg hl S f hstep hne hs k) (by norm_num))
  simp only [mul_sum]
  rw [sum_comm]
  have hsum := sum_le_sum (s := range (2*g+1)) (fun k _ => one k)
  simp only [mul_sum] at hsum
  refine hsum.trans ?_
  have hcard : ∑ k ∈ range (2*g+1), c k = V := total_card (2*g)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_div, ← sum_div, ← mul_sum, hcard, Nat.cast_succ]
  have hA : (((2*g:ℕ):ℝ)+1)*A = V/2 := by unfold A; field_simp
  rw [hA, pow_mul (2:ℝ) 2 l, show (2:ℝ)^2=4 by norm_num]
  unfold V
  linarith only [show (0:ℝ) ≤ 4^l*2^(2*g) by positivity]

section HalfSpacing
open Eighth
open Adaptive (typical tail_charge shallow short)
open Dyadic (keys approx block_le coeff_block)

private theorem residual {k i h j : ℕ} {z : Res h} {C M R : ℝ}
    (hM : 0 < M) (hpow : R^k ≤ M^8) (t : ℕ)
    (hij : i+j=h)
    (ih : ∀ a b : ℕ, a+b=h → (root ((a:ℝ)+1))^k * coeff h z t a b ≤ C)
    (s : ℕ) (hs : s ≤ i) (he : (i:ℝ)+1 ≤ R * (((i-s:ℕ):ℝ)+1)) :
    (root ((i:ℝ)+1))^k * coeff h z t (i-s) (j+s) ≤ M * C := by
  have hw : (root ((i:ℝ)+1))^k ≤ M * (root (((i-s:ℕ):ℝ)+1))^k := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg (root_nonneg _) _)
      (mul_nonneg hM.le (pow_nonneg (root_nonneg _) _)) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, eighth_pow (by positivity), eighth_pow (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) he k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  refine (mul_le_mul_of_nonneg_right hw (coeff_nonneg h z t (i-s) (j+s))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih (i-s) (j+s) (by omega)) hM.le

private theorem regular {k i h j p d : ℕ} {z : Res h} {C M R : ℝ}
    (hM : 0 < M) (hpow : R^k ≤ M^8) (t : ℕ)
    (hij : i+j=h) (hp : ∀ s ≤ p+d, s ≤ i ∧ (i:ℝ)+1 ≤ R * (((i-s:ℕ):ℝ)+1))
    (ih : ∀ a b : ℕ, a+b=h → (root ((a:ℝ)+1))^k * coeff h z t a b ≤ C) :
    (root ((i:ℝ)+1))^k * (coeff h z (t+d) (i-p) (j+p) * 2^d) ≤
      (M*C) * ∑ q ∈ range (d+1), ‖block h (z*3^(j+p)*2^t) d q‖ := by
  refine (mul_le_mul_of_nonneg_left (coeff_block h z t (i-p) (j+p) d)
    (pow_nonneg (root_nonneg _) _)).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro q hq
  have hq' := mem_range.mp hq
  rw [mul_left_comm, Nat.sub_sub, Nat.add_assoc, mul_comm (M*C)]
  exact mul_le_mul_of_nonneg_left (residual (z := z) hM hpow t hij ih
    (p+q) (hp (p+q) (by omega)).1 (hp (p+q) (by omega)).2) (norm_nonneg _)

theorem deep {k i h j l g : ℕ} {z : Res h} {C M R : ℝ}
    (t : ℕ) (s : ℤ)
    (hi : 2^27 ≤ i) (hij : i+j=h) (hl : i/2048 ≤ l)
    (hu : l+1 ≤ i) (hf : (2^(2*g-4))^2+2 ≤ 4*(l+1))
    (hg : 3 ≤ g) (htop : 2*g ≤ 70) (hC : 1 ≤ C)
    (hM : 0 < M) (hmax : M ≤ 5^8) (hpow : R^k ≤ M^8)
    (hd : (25/4)*(((2*g:ℕ):ℝ)+1)*M^2 ≤ 2^(2*g))
    (hbound : ∀ a ≤ l+1+i/384+2*g, a ≤ i ∧ (i:ℝ)+1 ≤ R * (((i-a:ℕ):ℝ)+1))
    (hb : red z (t+2*g+2*(l+1)) j (fun _ => 0) 0 = 4^l*s)
    (hs : ¬ (4:ℤ) ∣ s)
    (hA : (root ((i:ℝ)+1))^k ≤ ((i:ℝ)+1)^8)
    (ih : ∀ a b : ℕ, a+b=h → (root ((a:ℝ)+1))^k * coeff h z t a b ≤ C) :
    (root ((i:ℝ)+1))^k * coeff h z (t+2*g+2*(l+1)) i j ≤ C := by
  let L := l+1
  let A := (root ((i:ℝ)+1))^k
  let W := fun p => ((CollatzUniformPrefixBound.slice (2*L) p).card:ℝ)
  let F := fun p => A * (coeff h z (t+2*g) (i-p) (j+p) * (2:ℝ)^(2*g))
  let G := typical i L
  let I := range (2*L+1)
  let S := I.filter G
  let T := I.filter (fun p => ¬ G p)
  let U := fun p => z*3^(j+p)*2^t
  have hA0 : 0 ≤ A := pow_nonneg (root_nonneg _) _
  have hC0 : 0 ≤ C := by linarith
  have hg₀ : 2 ≤ g := by omega
  obtain ⟨v,hv,hx,hgap⟩ := keys z t s hg₀ hij (by omega) hb hs
  obtain ⟨hstep,hne⟩ := Adaptive.orbit (j := j) hg₀ hs v U hv
  have hgood : (∑ p ∈ S, W p * F p) ≤ C * ((99/100)*2^(2*L)*2^(2*g)) := by
    have hav := average hg hf hM hmax hd S (filter_subset _ _) U
      (fun p => (v p : ZMod (2^(2*g)))) hstep hne hgap (by
        intro p hp q
        obtain ⟨hp',hp''⟩ := (show typical i L p from (mem_filter.mp hp).2)
        exact approx (U p) (3^j*(s*3^p)) (v p) (hv p) (hx p (by omega)) htop q)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hav hC0)
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',hp''⟩ := (show typical i L p from (mem_filter.mp hp).2)
    have hr : F p ≤ (M*C) * ∑ q ∈ range (2*g+1), ‖block h (U p) (2*g) q‖ :=
      regular (p := p) (d := 2*g) (z := z) hM hpow t hij (fun a ha => hbound a (by omega)) ih
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*L) p).card : 0 ≤ W p)).trans_eq (by ring)
  have hbad : (∑ p ∈ T, W p * F p) ≤ C * ((1/100)*2^(2*L)*2^(2*g)) := by
    have ht : A * (∑ p ∈ T, W p) ≤ (1/100)*2^(2*L) :=
      tail_charge (l := L) hi (by omega) (by omega) hA T (filter_subset _ _) (fun p hp =>
        (mem_filter.mp hp).2)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^(2*g)))
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro p _
    have hh : F p ≤ A * (1*2^(2*g)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (coeff_le_one h z (t+2*g) (i-p) (j+p)) (by positivity)) hA0
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*L) p).card : 0 ≤ W p)).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*L))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coeff_block h z (t+2*g) i j (2*L)) hA0).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*g))
  calc
    _ ≤ ∑ p ∈ I, W p * F p := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum ?_
      intro p _
      rw [mul_left_comm, mul_assoc]
      refine (mul_le_mul_of_nonneg_right (block_le _ _ _ _)
        (mul_nonneg (mul_nonneg hA0 (coeff_nonneg _ _ _ _ _)) (by positivity))).trans_eq ?_
      unfold W F
      ring
    _ ≤ _ := by
      rw [← sum_filter_add_sum_filter_not I G (fun p => W p * F p)]
      exact (add_le_add hgood hbad).trans_eq (by ring)

private theorem moment_scale {e p : ℕ} (h : 8*e ≤ p) : (2:ℝ)^e ≤ (root 2)^p := by
  apply (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg (root_nonneg _) _)
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [eighth_pow (by norm_num), ← pow_mul, Nat.mul_comm e 8]
  exact pow_le_pow_right₀ (by norm_num) h

private theorem dominate {k r : ℕ} (i : ℕ) (hrk : k ≤ 8*r) :
    (root ((i:ℝ)+1))^k ≤ ((i:ℝ)+1)^r := by
  have h1 : 1 ≤ root ((i:ℝ)+1) := by
    apply (pow_le_pow_iff_left₀ zero_le_one (root_nonneg _) (by decide : (8:ℕ) ≠ 0)).mp
    rw [one_pow, root_eight (by positivity)]
    simp
  refine (pow_le_pow_right₀ h1 hrk).trans_eq ?_
  rw [pow_mul, root_eight (by positivity)]

def Price (k g : ℕ) (R M : ℝ) : Prop :=
  0 < M ∧ M ≤ 5^8 ∧ R^k ≤ M^8 ∧ (25/4)*(((2*g:ℕ):ℝ)+1)*M^2 ≤ 2^(2*g)

def Plan (k m a g : ℕ) : Prop :=
  k ≤ 64 ∧ 27 ≤ m ∧ 3 ≤ a ∧ 2*a ≤ 70 ∧ 3 ≤ g ∧ 2*g ≤ 70 ∧
  (2^(2*a-4))^2+2 ≤ 4*(2^m/2048+1) ∧ (2^(2*g-4))^2+2 ≤ 2*2^m+4

theorem build {k p : ℕ} (m a g : ℕ) (A M : ℝ)
    (bounds : Plan k m a g)
    (cost : Price k a (101/50) A ∧ Price k g (49/10) M)
    (base : ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      i < 2^m → (root ((i:ℝ)+1))^k * coeff h z t i j ≤ (root 2)^p) :
    Stage k p := by
  obtain ⟨hk,hm,ha,ha',hg,hg',hfa,hfg⟩ := bounds
  let C := (root 2)^p
  have hC : 1 ≤ C := by simpa using (moment_scale (e := 0) (p := p) (by omega))
  intro h z hz t i j hij
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases hcut : 2^m ≤ i
    · have hi : 2^27 ≤ i := (Nat.pow_le_pow_right (by decide) hm).trans hcut
      let n := 199*i/250
      by_cases ht : 2*n+2 ≤ t
      · let b := red z t j (fun _ => 0) 0
        by_cases hl : depth b < i/2048
        · exact shallow hz hk hi hij (by omega) (zero_le_one.trans hC) hl ih
        have hne : b ≠ 0 := red_nonzero (n := 0) (c := fun _ => 0) (k := 0)
          hz hij t (by simp) le_rfl
        have hc := red_centered z hij t (fun _ => 0) 0 0 le_rfl
        obtain ⟨hb,hs,_,_⟩ := depth_spec hne hc
        have hu := Window.depth_room hne hc
        let l := depth b
        have step (d : ℕ) (R B : ℝ) (hd : 3 ≤ d) (hd' : 2*d ≤ 70)
            (hf : (2^(2*d-4))^2+2 ≤ 4*(l+1)) (hcost : Price k d R B)
            (hbound : ∀ q ≤ l+1+i/384+2*d, q ≤ i ∧
              (i:ℝ)+1 ≤ R * (((i-q:ℕ):ℝ)+1)) :
            (root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
          obtain ⟨hB,hmax,hpow,he⟩ := hcost
          let r := t-2*d-2*(l+1)
          have hr : r+2*d+2*(l+1)=t := by omega
          have hh := deep (z := z) (l := l) r (reduced b) hi hij (by omega)
            (by omega) hf hd hd' hC hB hmax hpow he hbound (by rw [hr]; exact hb) hs
            (dominate (r := 8) i hk) (ih r (by omega))
          rwa [hr] at hh
        by_cases half : 2*l < i
        · refine step a (101/50) A ha ha' (by omega) cost.1 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 50*((i:ℝ)+1) ≤ 101*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 50*(i+1) ≤ 101*(i-q+1) by omega)
          linarith only [he]
        · refine step g (49/10) M hg hg' (by omega) cost.2 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 10*((i:ℝ)+1) ≤ 49*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 10*(i+1) ≤ 49*(i-q+1) by omega)
          linarith only [he]
      · exact (short (z := z) (j := j) hi (by omega : t ≤ 2*(199*i/250)+1)
          (dominate (r := 8) i hk)).trans hC
    · exact base h z hz t i j hij (lt_of_not_ge hcut)

theorem advance {k p : ℕ} (prev : Stage k p) (m a g : ℕ) (A M : ℝ)
    (bounds : Plan (k+1) m a g)
    (cost : Price (k+1) a (101/50) A ∧ Price (k+1) g (49/10) M) :
    Stage (k+1) (m+p) := by
  refine build m a g A M bounds cost ?_
  intro h z hz t i j hij hi
  have hs : root ((i:ℝ)+1) ≤ (root 2)^m := by
    apply (pow_le_pow_iff_left₀ (root_nonneg _) (pow_nonneg (root_nonneg _) _)
      (by decide : (8:ℕ) ≠ 0)).mp
    rw [root_eight (by positivity), eighth_pow (by norm_num)]
    exact_mod_cast (show i+1 ≤ 2^m from hi)
  rw [pow_succ', mul_assoc, pow_add]
  exact mul_le_mul hs (prev h z hz t i j hij)
    (mul_nonneg (pow_nonneg (root_nonneg _) _) (coeff_nonneg h z t i j))
    (pow_nonneg (root_nonneg _) _)

end HalfSpacing

private theorem row8 : Eighth.Stage 8 120 := by
  refine Adaptive.build 28 4 6 (101/50) (49/10) (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price]) ?_
  intro h z _ t i j _ hi
  rw [Eighth.root_eight (by positivity), show (120:ℕ) = 8*15 by decide,
    pow_mul, Eighth.root_eight (by norm_num)]
  exact Staged.atom_below 14 h z t i j hi

private theorem row9 : Eighth.Stage 9 147 :=
  Adaptive.advance row8 27 4 6 (2205569 / 1000000) (5976827 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row10 : Eighth.Stage 10 174 :=
  Adaptive.advance row9 27 4 6 (2408183 / 1000000) (7290296 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row11 : Eighth.Stage 11 201 :=
  Adaptive.advance row10 27 4 6 (2629410 / 1000000) (8892414 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row12 : Eighth.Stage 12 228 :=
  Adaptive.advance row11 27 4 7 (2870961 / 1000000) (10846614 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row13 : Eighth.Stage 13 255 :=
  Adaptive.advance row12 27 5 7 (3134701 / 1000000) (13230269 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row14 : Eighth.Stage 14 282 :=
  Adaptive.advance row13 27 5 7 (3422670 / 1000000) (16137757 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row15 : Eighth.Stage 15 309 :=
  Adaptive.advance row14 27 5 8 (3737094 / 1000000) (19684196 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row16 : Eighth.Stage 16 336 :=
  Adaptive.advance row15 27 5 8 (4080401 / 1000000) (24010002 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row17 : Eighth.Stage 17 363 :=
  Adaptive.advance row16 27 5 8 (4455247 / 1000000) (29286447 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row18 : Eighth.Stage 18 390 :=
  advance row17 27 6 9 (4864528 / 1000000) (35722447 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row19 : Eighth.Stage 19 417 :=
  advance row18 27 6 9 (5311408 / 1000000) (43572824 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row20 : Eighth.Stage 20 446 :=
  Adaptive.advance row19 29 6 9 (5799340 / 1000000) (53148402 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row21 : Eighth.Stage 21 475 :=
  Adaptive.advance row20 29 6 9 (6332095 / 1000000) (64828313 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row22 : Eighth.Stage 22 506 :=
  advance row21 31 6 10 (6913793 / 1000000) (79075005 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row23 : Eighth.Stage 23 539 :=
  Adaptive.advance row22 33 6 10 (7548928 / 1000000) (96452555 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row24 : Eighth.Stage 24 572 :=
  Adaptive.advance row23 33 6 10 (8242410 / 1000000) (117649002 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row25 : Eighth.Stage 25 607 :=
  advance row24 35 7 11 (8999598 / 1000000) (143503586 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row26 : Eighth.Stage 26 644 :=
  Adaptive.advance row25 37 6 11 (9826345 / 1000000) (175039984 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row27 : Eighth.Stage 27 681 :=
  Adaptive.advance row26 37 7 11 (10729042 / 1000000) (213506830 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row28 : Eighth.Stage 28 720 :=
  advance row27 39 7 12 (11714664 / 1000000) (260427165 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row29 : Eighth.Stage 29 759 :=
  advance row28 39 7 12 (12790831 / 1000000) (317658728 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row30 : Eighth.Stage 30 800 :=
  Adaptive.advance row29 41 7 12 (13965860 / 1000000) (387467519 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row31 : Eighth.Stage 31 843 :=
  advance row30 43 8 13 (15248833 / 1000000) (472617514 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row32 : Eighth.Stage 32 886 :=
  advance row31 43 8 13 (16649666 / 1000000) (576480102 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row33 : Eighth.Stage 33 931 :=
  Adaptive.advance row32 45 7 13 (18179186 / 1000000) (703167567 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row34 : Eighth.Stage 34 976 :=
  Adaptive.advance row33 45 8 13 (19849216 / 1000000) (857695913 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row35 : Eighth.Stage 35 1023 :=
  advance row34 47 8 14 (21672663 / 1000000) (1046183463 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row36 : Eighth.Stage 36 1072 :=
  Adaptive.advance row35 49 8 14 (23663620 / 1000000) (1276093101 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row37 : Eighth.Stage 37 1121 :=
  Adaptive.advance row36 49 8 14 (25837477 / 1000000) (1556527760 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row38 : Eighth.Stage 38 1172 :=
  advance row37 51 9 15 (28211036 / 1000000) (1898590837 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row39 : Eighth.Stage 39 1223 :=
  advance row38 51 9 15 (30802641 / 1000000) (2315825813 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row40 : Eighth.Stage 40 1276 :=
  Adaptive.advance row39 53 8 15 (33632323 / 1000000) (2824752492 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row41 : Eighth.Stage 41 1331 :=
  advance row40 55 9 16 (36721954 / 1000000) (3445521072 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row42 : Eighth.Stage 42 1386 :=
  advance row41 55 9 16 (40095414 / 1000000) (4202709970 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row43 : Eighth.Stage 43 1443 :=
  Adaptive.advance row42 57 9 16 (43778777 / 1000000) (5126298961 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row44 : Eighth.Stage 44 1500 :=
  Adaptive.advance row43 57 9 16 (47800512 / 1000000) (6252856188 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row45 : Eighth.Stage 45 1559 :=
  advance row44 59 10 17 (52191703 / 1000000) (7626986018 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row46 : Eighth.Stage 46 1620 :=
  Adaptive.advance row45 61 9 17 (56986290 / 1000000) (9303095094 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row47 : Eighth.Stage 47 1681 :=
  Adaptive.advance row46 61 9 17 (62221332 / 1000000) (11347546478 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row48 : Eighth.Stage 48 1744 :=
  advance row47 63 10 18 (67937291 / 1000000) (13841287203 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row49 : Eighth.Stage 49 1807 :=
  advance row48 63 10 18 (74178346 / 1000000) (16883053248 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row50 : Eighth.Stage 50 1872 :=
  Adaptive.advance row49 65 10 18 (80992735 / 1000000) (20593278849 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row51 : Eighth.Stage 51 1939 :=
  advance row50 67 10 19 (88433128 / 1000000) (25118864905 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row52 : Eighth.Stage 52 2006 :=
  advance row51 67 11 19 (96557032 / 1000000) (30638995314 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row53 : Eighth.Stage 53 2075 :=
  Adaptive.advance row52 69 10 19 (105427238 / 1000000) (37372231484 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row54 : Eighth.Stage 54 2144 :=
  Adaptive.advance row53 69 10 19 (115112305 / 1000000) (45585165955 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row55 : Eighth.Stage 55 2215 :=
  advance row54 71 11 20 (125687090 / 1000000) (55602977736 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row56 : Eighth.Stage 56 2288 :=
  Adaptive.advance row55 73 11 20 (137233327 / 1000000) (67822307286 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row57 : Eighth.Stage 57 2361 :=
  Adaptive.advance row56 73 11 20 (149840258 / 1000000) (82726960910 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row58 : Eighth.Stage 58 2436 :=
  advance row57 75 11 21 (163605324 / 1000000) (100907066352 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row59 : Eighth.Stage 59 2511 :=
  advance row58 75 12 21 (178634917 / 1000000) (123082438031 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row60 : Eighth.Stage 60 2588 :=
  Adaptive.advance row59 77 11 21 (195045203 / 1000000) (150131077033 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row61 : Eighth.Stage 61 2667 :=
  advance row60 79 12 22 (212963019 / 1000000) (183123934265 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row62 : Eighth.Stage 62 2746 :=
  advance row61 79 12 22 (232526854 / 1000000) (223367313173 / 1000000)
    (by unfold Plan; decide) (by norm_num [Price])

private theorem row63 : Eighth.Stage 63 2827 :=
  Adaptive.advance row62 81 12 22 (253887920 / 1000000) (272454590899 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

private theorem row64 : Eighth.Stage 64 2908 :=
  Adaptive.advance row63 81 12 22 (277211318 / 1000000) (332329305698 / 1000000)
    (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price])

theorem order8 : Staged.Bound 8 364 := Eighth.finish row64 (by decide)

#print axioms order8
end CollatzDeltaOne.Positive.Windows.Refined
end
