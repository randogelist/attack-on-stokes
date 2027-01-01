import CollatzDeltaOne.Positive.Windows.Adaptive.Moments

/-!
Use a separate Cauchy estimate at each weight of the short block.
The sum of the square roots of the binomial coefficients is bounded
by a finite recurrence. Choose an even spacing in each of three ranges
of the middle length, subject to the energy and cutoff inequalities.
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

private def spanAux (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, k, c => spanAux d n (k+1) (c*(d-k)/(k+1)) + (Nat.sqrt c+1)

def binSpan (d : ℕ) : ℕ := spanAux d (d+1) 0 1

private def atom (d j : ℕ) : ℕ := Nat.sqrt (Nat.choose d j) + 1

private theorem spanAux_eq (d n k : ℕ) :
    (∑ j ∈ range n, atom d (j+k)) = spanAux d n k (Nat.choose d k) := by
  induction n generalizing k with
  | zero => simp [spanAux]
  | succ n ih =>
    have h : Nat.choose d k * (d-k) / (k+1) = Nat.choose d (k+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega : 0 < k+1)]
    rw [sum_range_succ', spanAux, h, ← ih (k+1), Nat.zero_add]
    have he (j : ℕ) : j + 1 + k = j + (k+1) := by omega
    simp only [he, atom]

private theorem span_eq (d : ℕ) :
    (∑ j ∈ range (d+1), (atom d j : ℝ)) = (binSpan d : ℝ) := by
  exact_mod_cast (show (∑ j ∈ range (d+1), atom d j) = binSpan d by
    simpa only [Nat.add_zero, Nat.choose_zero_right, binSpan] using spanAux_eq d (d+1) 0)

private theorem atom_bound (d j : ℕ) :
    ((CollatzUniformPrefixBound.slice d j).card:ℝ) ≤ (atom d j : ℝ)^2 := by
  rw [slice_card, atom]
  exact_mod_cast (Nat.lt_succ_sqrt' (Nat.choose d j)).le

private theorem fibre {l r : ℕ} (hl : (2*r)^2+2 ≤ 4*l)
    (S : Finset ℕ) (hs : Spaced (2*r) S) :
    4*(r:ℝ) * (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)) ≤ 3*4^l := by
  have h := Quadratic.mass (l := l) (W := 2*r) ⟨r,rfl⟩ (by decide : 2 ≤ 2)
    (by omega : (2+1)*((2*r)^2+2) ≤ 12*l) S hs
  have hc : 2*(∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ))*(2*r) ≤
      (2+1)*4^l := by
    simp only [slice_card]
    exact_mod_cast h
  linarith only [hc]

private theorem energy {l g r : ℕ} (hg : 2 ≤ g) (hr : 2*r ≤ 2^(2*g-3))
    (hl : (2*r)^2+2 ≤ 4*l) (S : Finset ℕ) (f : ℕ → ZMod (2^(2*g)))
    (hstep : ∀ p : ℕ, f p = f 0 * 3^p)
    (hne : ¬ (4:ℤ) ∣ ((f 0).val:ℤ))
    (hs : ∀ p q : ℕ, q < p → f p = f q → 2^(2*g-3) ≤ p-q) (k : ℕ) :
    16*(r:ℝ) * (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) *
      ‖model (2*g) (f p) k‖^2) ≤
      3*4^l * 2^(2*g) * ((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ) := by
  rw [regroup S (S.image f) f (fun p hp => mem_image_of_mem f hp), mul_sum]
  calc
    _ ≤ 12*4^l * ∑ u ∈ S.image f, ‖model (2*g) u k‖^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro u _
      let T := S.filter fun p => f p = u
      have hh := fibre hl T (fun p hp q hq hlt =>
        hr.trans (hs p q hlt (((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm)))
      have eq : (∑ p ∈ T, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) *
          ‖model (2*g) (f p) k‖^2) =
          (∑ p ∈ T, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)) *
            ‖model (2*g) u k‖^2 := by
        rw [sum_mul]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      rw [eq]
      linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖model (2*g) u k‖)]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (Adaptive.restricted hg f hstep hne S k)
        (by positivity : (0:ℝ) ≤ 3*4^l)
      linarith only [hh]

private theorem weighted_cauchy (S : Finset ℕ) (w y : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ p ∈ S, w p * y p)^2 ≤ (∑ p ∈ S, w p) * ∑ p ∈ S, w p * y p^2 := by
  have ha (p : ℕ) : Real.sqrt (w p) * (Real.sqrt (w p) * y p) = w p * y p := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hw p)]
  have hb (p : ℕ) : Real.sqrt (w p) ^ 2 = w p := Real.sq_sqrt (hw p)
  simpa only [ha, mul_pow, hb] using sum_mul_sq_le_sq_mul_sq S
    (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * y p)

private theorem cell {C V W Q M B T u y : ℝ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hW : 0 < W) (hu : 0 ≤ u)
    (hq : Q ≤ u^2) (hy : y^2 ≤ C*T) (he : W*T ≤ 3*C*V*Q)
    (hd : 3*M^2*B^2 ≤ W*(989/1000)^2*V) :
    B * (M*y) ≤ (989/1000)*C*V*u := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hW
  calc
    _ ≤ W * ((B*M)^2 * (C*T)) := by
      rw [← mul_assoc B M y, mul_pow (B*M)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (sq_nonneg _)) hW.le
    _ = (B*M)^2 * C * (W*T) := by ring
    _ ≤ (B*M)^2 * C * (3*C*V*u^2) :=
      mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left hq (by positivity))) (by positivity)
    _ = (3*M^2*B^2) * (C^2*V*u^2) := by ring
    _ ≤ (W*(989/1000)^2*V) * (C^2*V*u^2) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by ring

theorem average {h l g r : ℕ} {M : ℝ}
    (hg : 2 ≤ g) (hr : 0 < r) (hsr : 2*r ≤ 2^(2*g-3)) (hl : (2*r)^2+2 ≤ 4*l)
    (hM : 0 < M) (hmax : M ≤ 5^8)
    (hd : 3*M^2*(binSpan (2*g):ℝ)^2 ≤ 16*(r:ℝ)*(989/1000)^2*2^(2*g))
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
  let w := fun p => ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)
  let c := fun k => ((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ)
  let y := fun k p => ‖model (2*g) (f p) k‖
  let z := fun k p => ‖block h (u p) (2*g) k‖
  have hw₀ (p : ℕ) : 0 ≤ w p := Nat.cast_nonneg _
  have hc₀ (k : ℕ) : 0 ≤ c k := Nat.cast_nonneg _
  have hw : (∑ p ∈ S, w p) ≤ 4^l := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => hw₀ p)).trans_eq ?_
    unfold w
    rw [total_card, pow_mul, show (2:ℝ)^2=4 by norm_num]
  have one (k : ℕ) :
      (binSpan (2*g):ℝ) * (M * ∑ p ∈ S, w p * y k p) ≤
        (989/1000)*(4:ℝ)^l*2^(2*g)*(atom (2*g) k:ℝ) := by
    have hc : (∑ p ∈ S, w p * y k p)^2 ≤ 4^l * ∑ p ∈ S, w p * y k p^2 :=
      (weighted_cauchy S w (y k) hw₀).trans (mul_le_mul_of_nonneg_right hw
        (sum_nonneg fun p _ => mul_nonneg (hw₀ p) (sq_nonneg _)))
    exact cell (by positivity) (by positivity) (by positivity : 0 < 16*(r:ℝ))
      (by positivity) (atom_bound (2*g) k) hc (energy hg hsr hl S f hstep hne hs k) hd
  have model_sum : M * (∑ k ∈ range (2*g+1), ∑ p ∈ S, w p * y k p) ≤
      (989/1000)*(4:ℝ)^l*2^(2*g) := by
    have hpos : 0 < binSpan (2*g) := by
      rw [binSpan, spanAux]
      omega
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hpos : 0 < (binSpan (2*g):ℝ))
    have hh := sum_le_sum (s := range (2*g+1)) (fun k _ => one k)
    rw [← mul_sum, ← mul_sum, ← mul_sum, span_eq] at hh
    exact hh.trans_eq (mul_comm _ _)
  have each (k : ℕ) : M * (∑ p ∈ S, w p * z k p) ≤
      M * (∑ p ∈ S, w p * y k p) + (4:ℝ)^l * (c k/1000) := by
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hw (div_nonneg (hc₀ k) (by norm_num : (0:ℝ) ≤ 1000))))
    rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro p hp
    have h₁ : M * z k p ≤ M * (y k p + c k/2^40) :=
      mul_le_mul_of_nonneg_left (ha p hp k) hM.le
    have h₂ : M * c k ≤ 5^8 * c k :=
      mul_le_mul_of_nonneg_right hmax (hc₀ k)
    have h₃ : M * z k p ≤ M * y k p + c k/1000 := by
      linarith only [h₁,h₂,hc₀ k]
    rw [mul_left_comm M (w p), mul_left_comm M (w p), ← mul_add]
    exact mul_le_mul_of_nonneg_left h₃ (hw₀ p)
  have hh := sum_le_sum (s := range (2*g+1)) (fun k _ => each k)
  have hcard : ∑ k ∈ range (2*g+1), c k = (2:ℝ)^(2*g) := total_card (2*g)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_div, hcard] at hh
  have swap : (∑ p ∈ S, w p * (∑ k ∈ range (2*g+1), z k p)) =
      ∑ k ∈ range (2*g+1), ∑ p ∈ S, w p * z k p := by
    simp only [mul_sum]
    rw [sum_comm]
  change M * (∑ p ∈ S, w p * (∑ k ∈ range (2*g+1), z k p)) ≤ _
  rw [swap]
  refine hh.trans ((add_le_add model_sum le_rfl).trans_eq ?_)
  rw [pow_mul (2:ℝ) 2 l, show (2:ℝ)^2=4 by norm_num]
  ring

section FlexibleSpacing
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

theorem deep {k i h j l g r : ℕ} {z : Res h} {C M R : ℝ}
    (t : ℕ) (s : ℤ)
    (hi : 2^27 ≤ i) (hij : i+j=h) (hl : i/2048 ≤ l)
    (hu : l+1 ≤ i) (hf : (2*r)^2+2 ≤ 4*(l+1))
    (hr : 0 < r) (hsr : 2*r ≤ 2^(2*g-3))
    (hg : 2 ≤ g) (htop : 2*g ≤ 70) (hC : 1 ≤ C)
    (hM : 0 < M) (hmax : M ≤ 5^8) (hpow : R^k ≤ M^8)
    (hd : 3*M^2*(binSpan (2*g):ℝ)^2 ≤ 16*(r:ℝ)*(989/1000)^2*2^(2*g))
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
  obtain ⟨v,hv,hx,hgap⟩ := keys z t s hg hij (by omega) hb hs
  obtain ⟨hstep,hne⟩ := Adaptive.orbit (j := j) hg hs v U hv
  have hgood : (∑ p ∈ S, W p * F p) ≤ C * ((99/100)*2^(2*L)*2^(2*g)) := by
    have hav := average hg hr hsr hf hM hmax hd S (filter_subset _ _) U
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

def Price (k g r : ℕ) (R M : ℝ) : Prop :=
  0 < M ∧ M ≤ 5^8 ∧ R^k ≤ M^8 ∧
    3*M^2*(binSpan (2*g):ℝ)^2 ≤ 16*(r:ℝ)*(989/1000)^2*2^(2*g)

def Plan (k m a b g u v w : ℕ) : Prop :=
  k ≤ 64 ∧ 27 ≤ m ∧ 2 ≤ a ∧ 2*a ≤ 70 ∧ 2 ≤ b ∧ 2*b ≤ 70 ∧ 2 ≤ g ∧ 2*g ≤ 70 ∧
  0 < u ∧ 2*u ≤ 2^(2*a-3) ∧ 0 < v ∧ 2*v ≤ 2^(2*b-3) ∧ 0 < w ∧ 2*w ≤ 2^(2*g-3) ∧
  (2*u)^2+2 ≤ 4*(2^m/2048+1) ∧ (2*v)^2+2 ≤ 2*2^m+4 ∧ (2*w)^2+2 ≤ 3*2^m+4

theorem build {k p : ℕ} (m a middle g u v w : ℕ) (A B M : ℝ)
    (bounds : Plan k m a middle g u v w)
    (cost : Price k a u (101/50) A ∧ Price k middle v (81/20) B ∧ Price k g w (49/10) M)
    (base : ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      i < 2^m → (root ((i:ℝ)+1))^k * coeff h z t i j ≤ (root 2)^p) :
    Stage k p := by
  obtain ⟨hk,hm,ha,ha',hb₀,hb₁,hg,hg',hu₀,hu₁,hv₀,hv₁,hw₀,hw₁,hfa,hfb,hfg⟩ := bounds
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
        have step (d s : ℕ) (R X : ℝ) (hd : 2 ≤ d) (hd' : 2*d ≤ 70)
            (hs₀ : 0 < s) (hs₁ : 2*s ≤ 2^(2*d-3))
            (hf : (2*s)^2+2 ≤ 4*(l+1)) (hcost : Price k d s R X)
            (hbound : ∀ q ≤ l+1+i/384+2*d, q ≤ i ∧
              (i:ℝ)+1 ≤ R * (((i-q:ℕ):ℝ)+1)) :
            (root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
          obtain ⟨hB,hmax,hpow,he⟩ := hcost
          let r := t-2*d-2*(l+1)
          have hr : r+2*d+2*(l+1)=t := by omega
          have hh := deep (z := z) (l := l) r (reduced b) hi hij (by omega)
            (by omega) hf hs₀ hs₁ hd hd' hC hB hmax hpow he hbound (by rw [hr]; exact hb) hs
            (dominate (r := 8) i hk) (ih r (by omega))
          rwa [hr] at hh
        by_cases half : 2*l < i
        · refine step a u (101/50) A ha ha' hu₀ hu₁ (by omega) cost.1 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 50*((i:ℝ)+1) ≤ 101*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 50*(i+1) ≤ 101*(i-q+1) by omega)
          linarith only [he]
        by_cases third : 4*l < 3*i
        · refine step middle v (81/20) B hb₀ hb₁ hv₀ hv₁ (by omega) cost.2.1 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 20*((i:ℝ)+1) ≤ 81*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 20*(i+1) ≤ 81*(i-q+1) by omega)
          linarith only [he]
        · refine step g w (49/10) M hg hg' hw₀ hw₁ (by omega) cost.2.2 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 10*((i:ℝ)+1) ≤ 49*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 10*(i+1) ≤ 49*(i-q+1) by omega)
          linarith only [he]
      · exact (short (z := z) (j := j) hi (by omega : t ≤ 2*(199*i/250)+1)
          (dominate (r := 8) i hk)).trans hC
    · exact base h z hz t i j hij (lt_of_not_ge hcut)

theorem advance {k p : ℕ} (prev : Stage k p) (m a middle g u v w : ℕ) (A B M : ℝ)
    (bounds : Plan (k+1) m a middle g u v w)
    (cost : Price (k+1) a u (101/50) A ∧ Price (k+1) middle v (81/20) B ∧ Price (k+1) g w (49/10) M) :
    Stage (k+1) (m+p) := by
  refine build m a middle g u v w A B M bounds cost ?_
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

end FlexibleSpacing

private theorem row8 : Eighth.Stage 8 120 := by
  refine Adaptive.build 28 4 6 (101/50) (49/10) (by unfold Adaptive.Plan; decide) (by norm_num [Adaptive.Price]) ?_
  intro h z _ t i j _ hi
  rw [Eighth.root_eight (by positivity), show (120:ℕ) = 8*15 by decide,
    pow_mul, Eighth.root_eight (by norm_num)]
  exact Staged.atom_below 14 h z t i j hi

private theorem width4 : binSpan (2*4) = 47 := by decide +kernel
private theorem width5 : binSpan (2*5) = 94 := by decide +kernel
private theorem width6 : binSpan (2*6) = 195 := by decide +kernel
private theorem width7 : binSpan (2*7) = 395 := by decide +kernel
private theorem width8 : binSpan (2*8) = 812 := by decide +kernel
private theorem width9 : binSpan (2*9) = 1669 := by decide +kernel
private theorem width10 : binSpan (2*10) = 3412 := by decide +kernel
private theorem width11 : binSpan (2*11) = 6992 := by decide +kernel
private theorem width12 : binSpan (2*12) = 14283 := by decide +kernel
private theorem width13 : binSpan (2*13) = 29147 := by decide +kernel
private theorem width14 : binSpan (2*14) = 59398 := by decide +kernel
private theorem width15 : binSpan (2*15) = 120889 := by decide +kernel
private theorem width16 : binSpan (2*16) = 245763 := by decide +kernel
private theorem width17 : binSpan (2*17) = 499156 := by decide +kernel
private theorem width18 : binSpan (2*18) = 1012900 := by decide +kernel
private theorem width19 : binSpan (2*19) = 2053770 := by decide +kernel
private theorem width20 : binSpan (2*20) = 4161301 := by decide +kernel
private theorem width21 : binSpan (2*21) = 8426117 := by decide +kernel
private theorem width22 : binSpan (2*22) = 17051900 := by decide +kernel

private theorem row9 : Eighth.Stage 9 147 :=
  advance row8 27 4 5 5 9 39 60
    (2205569 / 1000000) (4823775 / 1000000) (5976827 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width5]; norm_num)

private theorem row10 : Eighth.Stage 10 174 :=
  advance row9 27 4 5 6 10 55 95
    (2408183 / 1000000) (5745382 / 1000000) (7290296 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width5, width6]; norm_num)

private theorem row11 : Eighth.Stage 11 201 :=
  advance row10 27 4 6 6 12 84 141
    (2629410 / 1000000) (6843066 / 1000000) (8892414 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width6]; norm_num)

private theorem row12 : Eighth.Stage 12 228 :=
  advance row11 27 4 6 6 14 119 210
    (2870961 / 1000000) (8150469 / 1000000) (10846614 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width6]; norm_num)

private theorem row13 : Eighth.Stage 13 255 :=
  advance row12 27 5 6 7 17 168 320
    (3134701 / 1000000) (9707658 / 1000000) (13230269 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width6, width7]; norm_num)

private theorem row14 : Eighth.Stage 14 282 :=
  advance row13 27 5 6 7 20 238 476
    (3422670 / 1000000) (11562356 / 1000000) (16137757 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width6, width7]; norm_num)

private theorem row15 : Eighth.Stage 15 309 :=
  advance row14 27 5 7 7 24 347 708
    (3737094 / 1000000) (13771404 / 1000000) (19684196 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7]; norm_num)

private theorem row16 : Eighth.Stage 16 336 :=
  advance row15 27 5 7 8 28 492 1112
    (4080401 / 1000000) (16402501 / 1000000) (24010002 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7, width8]; norm_num)

private theorem row17 : Eighth.Stage 17 363 :=
  advance row16 27 5 7 8 33 697 1655
    (4455247 / 1000000) (19536284 / 1000000) (29286447 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7, width8]; norm_num)

private theorem row18 : Eighth.Stage 18 390 :=
  advance row17 27 5 7 8 40 989 2462
    (4864528 / 1000000) (23268792 / 1000000) (35722447 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7, width8]; norm_num)

private theorem row19 : Eighth.Stage 19 417 :=
  advance row18 27 5 8 8 47 1482 3662
    (5311408 / 1000000) (27714414 / 1000000) (43572824 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width8]; norm_num)

private theorem row20 : Eighth.Stage 20 444 :=
  advance row19 27 5 8 9 56 2102 5754
    (5799340 / 1000000) (33009396 / 1000000) (53148402 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width8, width9]; norm_num)

private theorem row21 : Eighth.Stage 21 471 :=
  advance row20 27 6 8 9 72 2982 8561
    (6332095 / 1000000) (39316011 / 1000000) (64828313 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width6, width8, width9]; norm_num)

private theorem row22 : Eighth.Stage 22 499 :=
  advance row21 28 6 9 9 86 4467 12737
    (6913793 / 1000000) (46827538 / 1000000) (79075005 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width6, width9]; norm_num)

private theorem row23 : Eighth.Stage 23 528 :=
  advance row22 29 6 9 10 102 6337 19800
    (7548928 / 1000000) (55774181 / 1000000) (96452555 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width6, width9, width10]; norm_num)

private theorem row24 : Eighth.Stage 24 559 :=
  advance row23 31 6 9 10 121 8990 29459
    (8242410 / 1000000) (66430126 / 1000000) (117649002 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width6, width9, width10]; norm_num)

private theorem row25 : Eighth.Stage 25 591 :=
  advance row24 32 6 9 10 145 12752 43829
    (8999598 / 1000000) (79121945 / 1000000) (143503586 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width6, width9, width10]; norm_num)

private theorem row26 : Eighth.Stage 26 624 :=
  advance row25 33 6 10 10 172 18901 65209
    (9826345 / 1000000) (94238601 / 1000000) (175039984 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width6, width10]; norm_num)

private theorem row27 : Eighth.Stage 27 658 :=
  advance row26 34 6 10 11 205 26814 101854
    (10729042 / 1000000) (112243373 / 1000000) (213506830 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width6, width10, width11]; norm_num)

private theorem row28 : Eighth.Stage 28 693 :=
  advance row27 35 6 10 11 245 38038 151539
    (11714664 / 1000000) (133688049 / 1000000) (260427165 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width6, width10, width11]; norm_num)

private theorem row29 : Eighth.Stage 29 729 :=
  advance row28 36 7 10 11 299 53961 225462
    (12790831 / 1000000) (159229842 / 1000000) (317658728 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width7, width10, width11]; norm_num)

private theorem row30 : Eighth.Stage 30 767 :=
  advance row29 38 7 11 12 357 80365 349944
    (13965860 / 1000000) (189651526 / 1000000) (387467519 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width7, width11, width12]; norm_num)

private theorem row31 : Eighth.Stage 31 806 :=
  advance row30 39 7 11 12 425 114007 520652
    (15248833 / 1000000) (225885429 / 1000000) (472617514 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width7, width11, width12]; norm_num)

private theorem row32 : Eighth.Stage 32 846 :=
  advance row31 40 7 11 12 507 161731 774634
    (16649666 / 1000000) (269042008 / 1000000) (576480102 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width7, width11, width12]; norm_num)

private theorem row33 : Eighth.Stage 33 887 :=
  advance row32 41 7 11 13 604 229433 1199870
    (18179186 / 1000000) (320443873 / 1000000) (703167567 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width7, width11, width13]; norm_num)

private theorem row34 : Eighth.Stage 34 929 :=
  advance row33 42 7 12 13 720 339544 1785185
    (19849216 / 1000000) (381666331 / 1000000) (857695913 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width7, width12, width13]; norm_num)

private theorem row35 : Eighth.Stage 35 973 :=
  advance row34 44 7 12 13 858 481681 2656026
    (21672663 / 1000000) (454585656 / 1000000) (1046183463 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width7, width12, width13]; norm_num)

private theorem row36 : Eighth.Stage 36 1018 :=
  advance row35 45 7 12 13 1023 683319 3951676
    (23663620 / 1000000) (541436595 / 1000000) (1276093101 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width7, width12, width13]; norm_num)

private theorem row37 : Eighth.Stage 37 1064 :=
  advance row36 46 8 12 14 1288 969364 6104165
    (25837477 / 1000000) (644880854 / 1000000) (1556527760 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width8, width12, width14]; norm_num)

private theorem row38 : Eighth.Stage 38 1111 :=
  advance row37 47 8 13 14 1535 1431658 9081869
    (28211036 / 1000000) (768088674 / 1000000) (1898590837 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width8, width13, width14]; norm_num)

private theorem row39 : Eighth.Stage 39 1159 :=
  advance row38 48 8 13 14 1830 2030968 13512144
    (30802641 / 1000000) (914835984 / 1000000) (2315825813 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width8, width13, width14]; norm_num)

private theorem row40 : Eighth.Stage 40 1209 :=
  advance row39 50 8 13 15 2182 2881156 20818201
    (33632323 / 1000000) (1089620127 / 1000000) (2824752492 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width8, width13, width15]; norm_num)

private theorem row41 : Eighth.Stage 41 1260 :=
  advance row40 51 8 13 15 2601 4087244 30973638
    (36721954 / 1000000) (1297797683 / 1000000) (3445521072 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width8, width13, width15]; norm_num)

private theorem row42 : Eighth.Stage 42 1312 :=
  advance row41 52 8 14 15 3101 6019913 46083052
    (40095414 / 1000000) (1545748637 / 1000000) (4202709970 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width8, width14, width15]; norm_num)

private theorem row43 : Eighth.Stage 43 1365 :=
  advance row42 53 8 14 16 3697 8539923 70841817
    (43778777 / 1000000) (1841071903 / 1000000) (5126298961 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width8, width14, width16]; norm_num)

private theorem row44 : Eighth.Stage 44 1419 :=
  advance row43 54 9 14 16 4655 12114841 105399539
    (47800512 / 1000000) (2192818204 / 1000000) (6252856188 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width9, width14, width16]; norm_num)

private theorem row45 : Eighth.Stage 45 1474 :=
  advance row44 55 9 15 16 5549 17797189 156815046
    (52191703 / 1000000) (2611767455 / 1000000) (7626986018 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width9, width15, width16]; norm_num)

private theorem row46 : Eighth.Stage 46 1531 :=
  advance row45 57 9 15 16 6615 25247313 233311824
    (56986290 / 1000000) (3110759125 / 1000000) (9303095094 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width9, width15, width16]; norm_num)

private theorem row47 : Eighth.Stage 47 1589 :=
  advance row46 58 9 15 17 7887 35816151 357985445
    (62221332 / 1000000) (3705085732 / 1000000) (11347546478 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width9, width15, width17]; norm_num)

private theorem row48 : Eighth.Stage 48 1648 :=
  advance row47 59 9 15 17 9402 50809237 532616221
    (67937291 / 1000000) (4412961509 / 1000000) (13841287203 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width9, width15, width17]; norm_num)

private theorem row49 : Eighth.Stage 49 1708 :=
  advance row48 60 9 16 17 11209 74474203 792434561
    (74178346 / 1000000) (5256080612 / 1000000) (16883053248 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width9, width16, width17]; norm_num)

private theorem row50 : Eighth.Stage 50 1769 :=
  advance row49 61 9 16 18 13363 105650029 1213704572
    (80992735 / 1000000) (6260281976 / 1000000) (20593278849 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width9, width16, width18]; norm_num)

private theorem row51 : Eighth.Stage 51 1831 :=
  advance row50 62 9 16 18 15930 149876442 1805768229
    (88433128 / 1000000) (7456341202 / 1000000) (25118864905 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width9, width16, width18]; norm_num)

private theorem row52 : Eighth.Stage 52 1895 :=
  advance row51 64 10 16 18 19843 212616581 2686649597
    (96557032 / 1000000) (8880913723 / 1000000) (30638995314 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width10, width16, width18]; norm_num)

private theorem row53 : Eighth.Stage 53 1960 :=
  advance row52 65 10 17 18 23656 311057363 3997238371
    (105427238 / 1000000) (10577658187 / 1000000) (37372231484 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width10, width17, width18]; norm_num)

private theorem row54 : Eighth.Stage 54 2026 :=
  advance row53 66 10 17 19 28202 441269837 6112509477
    (115112305 / 1000000) (12598574450 / 1000000) (45585165955 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width10, width17, width19]; norm_num)

private theorem row55 : Eighth.Stage 55 2093 :=
  advance row54 67 10 17 19 33621 625990868 9094285112
    (125687090 / 1000000) (15005597210 / 1000000) (55602977736 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width10, width17, width19]; norm_num)

private theorem row56 : Eighth.Stage 56 2161 :=
  advance row55 68 10 17 19 40082 888038416 13530616516
    (137233327 / 1000000) (17872494107 / 1000000) (67822307286 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width10, width17, width19]; norm_num)

private theorem row57 : Eighth.Stage 57 2230 :=
  advance row56 69 10 18 20 47785 1296868878 20661472254
    (149840258 / 1000000) (21287126473 / 1000000) (82726960910 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width10, width18, width20]; norm_num)

private theorem row58 : Eighth.Stage 58 2301 :=
  advance row57 71 10 18 20 56967 1839754289 30740454506
    (163605324 / 1000000) (25354142000 / 1000000) (100907066352 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width10, width18, width20]; norm_num)

private theorem row59 : Eighth.Stage 59 2373 :=
  advance row58 72 11 18 20 71300 2609898272 45736118493
    (178634917 / 1000000) (30198181862 / 1000000) (123082438031 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width11, width18, width20]; norm_num)

private theorem row60 : Eighth.Stage 60 2446 :=
  advance row59 73 11 18 20 85001 3702434086 68046896782
    (195045203 / 1000000) (35967700574 / 1000000) (150131077033 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width11, width18, width20]; norm_num)

private theorem row61 : Eighth.Stage 61 2520 :=
  advance row60 74 11 19 21 101336 5398356597 103775315355
    (212963019 / 1000000) (42839515654 / 1000000) (183123934265 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width11, width19, width21]; norm_num)

private theorem row62 : Eighth.Stage 62 2595 :=
  advance row61 75 11 19 21 120809 7658175680 154398501780
    (232526854 / 1000000) (51024226519 / 1000000) (223367313173 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width11, width19, width21]; norm_num)

private theorem row63 : Eighth.Stage 63 2671 :=
  advance row62 76 11 19 21 144025 10863983084 229716452994
    (253887920 / 1000000) (60772668694 / 1000000) (272454590899 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width11, width19, width21]; norm_num)

private theorem row64 : Eighth.Stage 64 2749 :=
  advance row63 78 11 19 22 171702 15411781263 349922375749
    (277211318 / 1000000) (72383601129 / 1000000) (332329305698 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width11, width19, width22]; norm_num)

theorem order8 : Staged.Bound 8 344 := Eighth.finish row64 (by decide)

#print axioms order8
end CollatzDeltaOne.Positive.Windows.Refined
end
