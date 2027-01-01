import CollatzDeltaOne.PrimeTransfer.Prices.RefinedMoments

/-!
Start the short-window induction at 2^23 using separate exponential
tilts for the two bad sets. Above row 20 use the existing refined
induction. Row 56 gives the seventh moment used in the density proof.
Eight further rows give an eighth moment with the same initial data.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined
namespace Early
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


open Dyadic (block)

private theorem shallow_one {i h t j n : ℕ} {z : Res h}
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*(n+1)+2 ≤ t)
    (hlt : depth (red z t j (fun _ => 0) 0) < n)
    (w : Word (2*(n+1))) : 1 ≤ lowCount h z t j pairRho w := by
  have hc := red_chain (n := n+1) z hij (pc w) ht
  have hcard : 1 ≤ (large (3^(i+1)) (red z t j (pc w)) (n+1)).card := by
    by_contra hnone
    have small (a : ℕ) (ha : a ≤ n) :
        14 * |red z t j (pc w) a| < (3:ℤ)^(i+1) := by
      by_contra! hbig
      apply hnone
      exact Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), hbig⟩⟩
    have hm : ∀ a < n, phaseCarry z t j (pc w) a = 0 := by
      intro a ha
      exact small_zero (by positivity : 0 < (3:ℤ)^(i+1)) (fun b _ => pc_le_two w b)
        hc a (by omega) (small a ha.le) (small (a+1) ha)
    have hd := (zero_run (hc.take (Nat.le_succ n)) hm).1
    have hne := red_nonzero (n := 0) (c := pc w) (k := 0) hz hij t (by simp) le_rfl
    have hb := red_centered z hij t (pc w) 0 0 le_rfl
    have hx := ((depth_spec hne hb).2.2.2 n).mp hd
    have he : red z t j (pc w) 0 = red z t j (fun _ => 0) 0 :=
      red_history z t j (by intro a ha; omega)
    rw [he] at hx
    exact (not_le_of_gt hlt) hx
  refine (hcard.trans (red_large z hij t (pc w) (n+1))).trans ?_
  unfold lowCount
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha, hnorm⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨ha, ?_⟩
  simpa only [pairPhase, sum_pc, phaseAt] using hnorm

private theorem shallow_rho : (1+pairRho)/2 ≤ (99:ℝ)/100 := by
  have ht : (111961:ℝ)/1000000 ≤ Real.sin (π/28) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ π/28 by positivity))
    have hc : (π/28)^3 ≤ (11221/100000:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) _
    linarith only [hc, Real.pi_gt_d6]
  unfold pairRho
  rw [show π/14 = 2*(π/28) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 111961/1000000) ht 2]

private theorem shallow_weight {k i s : ℕ} (hk : k ≤ 56)
    (hi : 2^23 ≤ i) (hs : s ≤ 2*(i/1472+1)) :
    (Eighth.root ((i:ℝ)+1))^k ≤
      (101/100) * (Eighth.root (((i-s:ℕ):ℝ)+1))^k := by
  have he : (i:ℝ)+1 ≤ (10014/10000) * (((i-s:ℕ):ℝ)+1) := by
    have hc : 10000*((i:ℝ)+1) ≤ 10014*(((i-s:ℕ):ℝ)+1) := by
      exact_mod_cast (show 10000*(i+1) ≤ 10014*(i-s+1) by omega)
    linarith only [hc]
  have hp : ((10014:ℝ)/10000)^k ≤ ((101:ℝ)/100)^8 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10014/10000) hk).trans (by norm_num)
  apply (pow_le_pow_iff_left₀ (pow_nonneg (Eighth.root_nonneg _) _)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 101/100) (pow_nonneg (Eighth.root_nonneg _) _))
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [mul_pow, Eighth.eighth_pow (by positivity), Eighth.eighth_pow (by positivity)]
  refine (pow_le_pow_left₀ (by positivity) he k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

private theorem shallow {i h t j k : ℕ} {C : ℝ} {z : Res h}
    (hz : z * 3^h ≠ 0) (hk : k ≤ 56) (hi : 2^23 ≤ i) (hij : i+j=h)
    (ht : 2*(i/1472+1)+2 ≤ t) (hC : 0 ≤ C)
    (hlt : depth (red z t j (fun _ => 0) 0) < i/1472)
    (ih : ∀ a < t, ∀ b c : ℕ, b+c=h →
      (Eighth.root ((b:ℝ)+1))^k * coeff h z a b c ≤ C) :
    (Eighth.root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
  let n := i/1472+1
  let a := t-2*n
  have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
  have hat : a < t := by omega
  have hd := sum_prodDamp_many h z t j n 1 pairRho_nonneg pairRho_lt_one.le univ
    (fun w _ => shallow_one hz hij ht hlt w)
  rw [pow_one] at hd
  have hs : (∑ w : Word (2*n), prodDamp h z t j w) ≤ 4^n * (99/100:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_left shallow_rho (by positivity))
  have hc := coeff_paths h z a i j n
  rw [ha] at hc
  have hA : 0 ≤ (Eighth.root ((i:ℝ)+1))^k := pow_nonneg (Eighth.root_nonneg _) _
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc hA).trans ?_
  calc
    _ ≤ (∑ w : Word (2*n), prodDamp h z t j w) * (101/100*C) := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum ?_
      intro w _
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (prodDamp_nonneg h z t j w)
      have hw : wt w ≤ 2*(i/1472+1) := wt_le w
      refine (mul_le_mul_of_nonneg_right (shallow_weight hk hi hw)
        (coeff_nonneg h z a (i-wt w) (j+wt w))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih a hat (i-wt w) (j+wt w) (by omega)) (by norm_num)
    _ ≤ 4^n * (99/100) * (101/100*C) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ C * 4^n := by
      linarith only [mul_nonneg hC (by positivity : (0:ℝ) ≤ 4^n)]

private theorem log_budget {n : ℝ} (hn : 2^24 ≤ n) :
    11 * Real.log n ≤ (33/2000) * n / 1472 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^24) hn
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < n / 2^24)
  rw [Real.log_div hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at he
  linarith only [hn, Real.log_two_lt_d9, he]

private theorem narrow_tilt {n s d u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/100)
    (hs : 0 ≤ s) (hsn : s ≤ n) (hd : n*u ≤ d)
    (hb : 11 * Real.log n ≤ (49/100) * n * u^2) :
    11 * Real.log n + s * Real.log ((1+(1+u)^2)/(2*(1+u))) ≤ d * Real.log (1+u) := by
  have hn := hs.trans hsn
  have hlow : 99/100 * u ≤ Real.log (1+u) := by
    have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+u)⁻¹)
    rw [Real.log_inv] at ht
    have hi : (1+u)⁻¹ ≤ 1 - 99/100 * u := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      nlinarith only [hu.le, mul_le_mul_of_nonneg_left hu' hu.le]
    linarith only [ht, hi]
  have hhigh : Real.log ((1+(1+u)^2)/(2*(1+u))) ≤ u^2/2 := by
    refine (Real.log_le_sub_one_of_pos (by positivity : 0 < (1+(1+u)^2)/(2*(1+u)))).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ u^3 by positivity]
  calc
    _ ≤ (49/100) * n * u^2 + n * (u^2/2) :=
      add_le_add hb ((mul_le_mul_of_nonneg_left hhigh hs).trans
        (mul_le_mul_of_nonneg_right hsn (by positivity)))
    _ = (n*u) * (99/100*u) := by ring
    _ ≤ _ := mul_le_mul hd hlow (by positivity) ((by positivity : 0 ≤ n*u).trans hd)

private theorem upper_full {i t p : ℕ} (hi : 2^23 ≤ i) (ht : t ≤ 2*i)
    (hp : 2*i + 192*t ≤ 384*p) :
    (((2*i:ℕ):ℝ))^11 * ((CollatzUniformPrefixBound.slice t p).card:ℝ) ≤ (2:ℝ)^t := by
  let u := (1:ℝ) / 192
  have hn : (2:ℝ)^24 ≤ ((2*i:ℕ):ℝ) := by exact_mod_cast (show 2^24 ≤ 2*i by omega)
  have hd : ((2*i:ℕ):ℝ)*u ≤ 2*(p:ℝ)-(t:ℝ) := by
    have hh : 2*(i:ℝ)+192*(t:ℝ) ≤ 384*p := by exact_mod_cast hp
    unfold u
    push_cast
    linarith only [hh]
  have hu : 0 < u := by unfold u; positivity
  exact Peak.from_tilt (a := 1+u) (lt_of_lt_of_le (by positivity) hn) (by positivity)
    (narrow_tilt hu (by norm_num [u]) (Nat.cast_nonneg t)
      (Nat.cast_le.mpr ht) hd (by unfold u; linarith only [log_budget hn, hn]))

def typical (i l p : ℕ) : Prop := p ≤ l+i/192 ∧ 1000*p ≤ 1199*l

private theorem upper {i l p : ℕ} (hi : 2^23 ≤ i) (hl : l ≤ i)
    (hl' : i ≤ 1472*l) (hp : ¬ typical i l p) :
    (((2*i:ℕ):ℝ))^11 * ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) ≤ (2:ℝ)^(2*l) := by
  by_cases hh : l+i/192 < p
  · exact upper_full hi (by omega) (by omega)
  have hn : (2:ℝ)^24 ≤ ((2*i:ℕ):ℝ) := by exact_mod_cast (show 2^24 ≤ 2*i by omega)
  have he : ((2*i:ℕ):ℝ) ≤ 1472*((2*l:ℕ):ℝ) := by
    exact_mod_cast (show 2*i ≤ 1472*(2*l) by omega)
  have hd : (199/1000) * ((2*l:ℕ):ℝ) ≤ 2*(p:ℝ)-((2*l:ℕ):ℝ) := by
    have hh' : 1199*(l:ℝ) ≤ 1000*p := by
      exact_mod_cast (show 1199*l ≤ 1000*p by unfold typical at hp; omega)
    push_cast
    linarith only [hh']
  have hlow : (1:ℝ)/6 ≤ Real.log (6/5) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (6/5)⁻¹)
    rw [Real.log_inv, show (6/5:ℝ)⁻¹ - 1 = -(1/6) by norm_num] at h
    linarith only [h]
  have hhigh : Real.log ((1+((6:ℝ)/5)^2)/(2*(6/5))) ≤ 1/60 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1+(6/5)^2)/(2*(6/5)))).trans
      (by norm_num)
  refine Peak.from_tilt (a := 6/5) (lt_of_lt_of_le (by positivity) hn) (by norm_num) ?_
  have hd₀ := (show (0:ℝ) ≤ 199/1000*((2*l:ℕ):ℝ) by positivity).trans hd
  linarith only [log_budget hn, he, hd, mul_le_mul_of_nonneg_left hlow hd₀,
    mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg (α := ℝ) (2*l))]

theorem short {h i t j : ℕ} {z : Res h} {A : ℝ}
    (hi : 2^23 ≤ i) (ht : t ≤ 2*(199*i/250)+1)
    (ha : A ≤ ((i:ℝ)+1)^8) : A * coeff h z t i j ≤ 1 := by
  have hn : A ≤ ((2*i:ℕ):ℝ)^11 := by
    refine ha.trans ((pow_le_pow_left₀ (by positivity)
      (show (i:ℝ)+1 ≤ ((2*i:ℕ):ℝ) by exact_mod_cast (show i+1 ≤ 2*i by omega)) 8).trans ?_)
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 2*i by omega)) (by decide)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^t)
  rw [mul_assoc, one_mul]
  exact (mul_le_mul hn (Adaptive.coeff_card h z t i j)
    (mul_nonneg (coeff_nonneg _ _ _ _ _) (by positivity)) (by positivity)).trans
    (upper_full hi (by omega) (by omega))

theorem tail_charge {i l : ℕ} {A : ℝ} (hi : 2^23 ≤ i) (hl : l ≤ i) (hl' : i ≤ 1472*l)
    (hA : A ≤ ((i:ℝ)+1)^8)
    (S : Finset ℕ) (hS : S ⊆ range (2*l+1))
    (hf : ∀ p ∈ S, ¬ typical i l p) :
    A * (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)) ≤ (1/100)*(2:ℝ)^(2*l) := by
  let n : ℝ := ((2*i:ℕ):ℝ)
  have hn : 1000 ≤ n := by unfold n; exact_mod_cast (show 1000 ≤ 2*i by omega)
  have hn' : 0 < n := by linarith
  have ha : A ≤ n^8 := hA.trans (pow_le_pow_left₀ (by positivity)
    (show (i:ℝ)+1 ≤ n by unfold n; exact_mod_cast (show i+1 ≤ 2*i by omega)) 8)
  have hc : (S.card:ℝ) ≤ 2*n := by
    have h := card_le_card hS
    rw [card_range] at h
    unfold n
    exact_mod_cast (show S.card ≤ 2*(2*i) by omega)
  have hs := sum_le_sum (s := S) (fun p hp => upper hi hl hl' (hf p hp))
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hs
  have h2 : (2:ℝ)*n ≤ (1/100)*n^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hn 2
    linarith only [mul_le_mul_of_nonneg_right h hn'.le,hn']
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hn' 3)
  rw [← mul_assoc, ← pow_add]
  exact (hs.trans (mul_le_mul_of_nonneg_right (hc.trans h2) (by positivity))).trans_eq (by ring)

private theorem small_error {h i j l p : ℕ} {s : ℤ}
    (hij : i+j=h) (hb : 2*|(4:ℤ)^l*s| ≤ 3^(i+1))
    (hl : 3000 ≤ l) (hp : 15*p ≤ 18*l) :
    (2:ℤ)^200 * |3^j*(s*3^p)| ≤ 3^(h+1) := by
  have hpow : (2:ℤ)^200 * 3^p ≤ 4^l := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (15:ℕ) ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p 15, four_eq, ← pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by decide : (1:ℤ) ≤ 3) hp) (by positivity : (0:ℤ) ≤ 2^(200*15))) ?_
    rw [pow_mul (3:ℤ)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by decide : (3:ℤ)^18 ≤ 2^29) l)
      (by positivity : (0:ℤ) ≤ 2^(200*15))) ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 3^j), abs_mul,
    abs_of_pos (by positivity : (0:ℤ) < 3^p)]
  rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 4^l)] at hb
  calc
    _ = 3^j * ((2^200 * 3^p) * |s|) := by ring
    _ ≤ 3^j * (4^l * |s|) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (abs_nonneg s)) (by positivity)
    _ ≤ 3^j * 3^(i+1) := mul_le_mul_of_nonneg_left
      (by linarith only [hb,show (0:ℤ) ≤ 3^(i+1) by positivity]) (by positivity)
    _ = _ := by rw [← pow_add, show j+(i+1)=h+1 by omega]

section FlexibleSpacing
open Eighth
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
    (hi : 2^23 ≤ i) (hij : i+j=h) (hl : i/1472 ≤ l)
    (hu : l+1 ≤ i) (hf : (2*r)^2+2 ≤ 4*(l+1))
    (hr : 0 < r) (hsr : 2*r ≤ 2^(2*g-3))
    (hg : 2 ≤ g) (htop : 2*g ≤ 70) (hC : 1 ≤ C)
    (hM : 0 < M) (hmax : M ≤ 5^8) (hpow : R^k ≤ M^8)
    (hd : 3*M^2*(binSpan (2*g):ℝ)^2 ≤ 16*(r:ℝ)*(989/1000)^2*2^(2*g))
    (hbound : ∀ a ≤ l+1+i/192+2*g, a ≤ i ∧ (i:ℝ)+1 ≤ R * (((i-a:ℕ):ℝ)+1))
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
  obtain ⟨v,hv,_,hgap⟩ := keys z t s hg hij (by omega) hb hs
  have hx (p : ℕ) (hp : 15*p ≤ 18*l) : (2:ℤ)^200 * |3^j*(s*3^p)| ≤ 3^(h+1) := by
    have hc := red_centered z hij (t+2*g+2*(l+1)) (fun _ => 0) 0 0 le_rfl
    rw [hb] at hc
    exact small_error hij hc (by omega) hp
  obtain ⟨hstep,hne⟩ := Adaptive.orbit (j := j) hg hs v U hv
  have hgood : (∑ p ∈ S, W p * F p) ≤ C * ((99/100)*2^(2*L)*2^(2*g)) := by
    have hav := Refined.average hg hr hsr hf hM hmax hd S (filter_subset _ _) U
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

def Plan (k m a b g u v w : ℕ) : Prop :=
  k ≤ 56 ∧ 23 ≤ m ∧ 2 ≤ a ∧ 2*a ≤ 70 ∧ 2 ≤ b ∧ 2*b ≤ 70 ∧ 2 ≤ g ∧ 2*g ≤ 70 ∧
  0 < u ∧ 2*u ≤ 2^(2*a-3) ∧ 0 < v ∧ 2*v ≤ 2^(2*b-3) ∧ 0 < w ∧ 2*w ≤ 2^(2*g-3) ∧
  (2*u)^2+2 ≤ 4*(2^m/1472+1) ∧ (2*v)^2+2 ≤ 2*2^m+4 ∧ (2*w)^2+2 ≤ 3*2^m+4

theorem build {k p : ℕ} (m a middle g u v w : ℕ) (A B M : ℝ)
    (bounds : Plan k m a middle g u v w)
    (cost : Price k a u (203/100) A ∧ Price k middle v (409/100) B ∧ Price k g w (496/100) M)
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
    · have hi : 2^23 ≤ i := (Nat.pow_le_pow_right (by decide) hm).trans hcut
      let n := 199*i/250
      by_cases ht : 2*n+2 ≤ t
      · let b := red z t j (fun _ => 0) 0
        by_cases hl : depth b < i/1472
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
            (hbound : ∀ q ≤ l+1+i/192+2*d, q ≤ i ∧
              (i:ℝ)+1 ≤ R * (((i-q:ℕ):ℝ)+1)) :
            (root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
          obtain ⟨hB,hmax,hpow,he⟩ := hcost
          let r := t-2*d-2*(l+1)
          have hr : r+2*d+2*(l+1)=t := by omega
          have hh := deep (z := z) (l := l) r (reduced b) hi hij (by omega)
            (by omega) hf hs₀ hs₁ hd hd' hC hB hmax hpow he hbound (by rw [hr]; exact hb) hs
            (dominate (k := k) (r := 8) i (by omega)) (ih r (by omega))
          rwa [hr] at hh
        by_cases half : 2*l < i
        · refine step a u (203/100) A ha ha' hu₀ hu₁ (by omega) cost.1 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 100*((i:ℝ)+1) ≤ 203*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 100*(i+1) ≤ 203*(i-q+1) by omega)
          linarith only [he]
        by_cases third : 4*l < 3*i
        · refine step middle v (409/100) B hb₀ hb₁ hv₀ hv₁ (by omega) cost.2.1 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 100*((i:ℝ)+1) ≤ 409*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 100*(i+1) ≤ 409*(i-q+1) by omega)
          linarith only [he]
        · refine step g w (496/100) M hg hg' hw₀ hw₁ (by omega) cost.2.2 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 100*((i:ℝ)+1) ≤ 496*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 100*(i+1) ≤ 496*(i-q+1) by omega)
          linarith only [he]
      · exact (short (z := z) (j := j) hi (by omega : t ≤ 2*(199*i/250)+1)
          (dominate (k := k) (r := 8) i (by omega))).trans hC
    · exact base h z hz t i j hij (lt_of_not_ge hcut)

theorem advance {k p : ℕ} (prev : Stage k p) (m a middle g u v w : ℕ) (A B M : ℝ)
    (bounds : Plan (k+1) m a middle g u v w)
    (cost : Price (k+1) a u (203/100) A ∧ Price (k+1) middle v (409/100) B ∧ Price (k+1) g w (496/100) M) :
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

private theorem atom_char_norm {h : ℕ} (u : Res h) :
    ‖ZMod.stdAddChar u‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private theorem transform_le_choose (h : ℕ) (z : Res h) (t i j : ℕ) :
    ‖cyclicFT (sMass t h i j) z‖ ≤ (Nat.choose t i : ℝ) := by
  rw [sMass_ft_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [atom_char_norm, sum_const, nsmul_eq_mul, mul_one, slice_card, le_refl]

private theorem choose_atom (t i : ℕ) :
    (Nat.choose t i : ℝ) * Real.sqrt (((t/2:ℕ):ℝ)+1) ≤ (2:ℝ)^t := by
  let l := t/2
  have he (j : ℕ) :
      (Nat.choose (2*l) j : ℝ) * Real.sqrt ((l:ℝ)+1) ≤ (2:ℝ)^(2*l) := by
    have hh := slice_atom l j
    rw [slice_card, le_div_iff₀ (by positivity)] at hh
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact hh
  change (Nat.choose t i : ℝ) * Real.sqrt ((l:ℝ)+1) ≤ (2:ℝ)^t
  rcases (show t = 2*l ∨ t = 2*l+1 by unfold l; omega) with ht | ht
  · rw [ht]
    exact he i
  · rw [ht, pow_succ]
    cases i with
    | zero =>
      have hh := he 0
      rw [Nat.choose_zero_right] at hh ⊢
      exact hh.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    | succ i =>
      rw [Nat.choose_succ_succ' (2*l) i, Nat.cast_add, add_mul, mul_two]
      exact add_le_add (he i) (he (i+1))

/-- Initial order-one bound below the first attenuation threshold. -/
private theorem atom_below (h : ℕ) (z : Res h) (t i j : ℕ) (hi : i < 2^23) :
    ((i:ℝ)+1) * coeff h z t i j ≤ (2:ℝ)^12 := by
  rw [coeff, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (transform_le_choose h z t i j)
    (by positivity : 0 ≤ (i:ℝ)+1)).trans ?_
  by_cases hit : i ≤ t
  · have hs : (i:ℝ)+1 ≤ (2:ℝ)^23 := by
      exact_mod_cast (show i+1 ≤ 2^23 from hi)
    have hw : (i:ℝ)+1 ≤ 2 * (((t/2:ℕ):ℝ)+1) := by
      exact_mod_cast (show i+1 ≤ 2 * (t/2+1) by omega)
    have hscale : (i:ℝ)+1 ≤ (2:ℝ)^12 * Real.sqrt (((t/2:ℕ):ℝ)+1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc
        _ = ((i:ℝ)+1) * ((i:ℝ)+1) := sq _
        _ ≤ (2:ℝ)^23 * (2 * (((t/2:ℕ):ℝ)+1)) :=
          mul_le_mul hs hw (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          norm_num
    calc
      _ ≤ (2:ℝ)^12 * Real.sqrt (((t/2:ℕ):ℝ)+1) * (Nat.choose t i : ℝ) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = (2:ℝ)^12 * ((Nat.choose t i : ℝ) * Real.sqrt (((t/2:ℕ):ℝ)+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (choose_atom t i) (by positivity)
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hit), Nat.cast_zero, mul_zero]
    positivity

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

private theorem row8 : Eighth.Stage 8 96 := by
  refine build 23 4 5 5 7 28 41
    (2030001 / 1000000) (4090001 / 1000000) (4960001 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width5]; norm_num) ?_
  intro h z _ t i j _ hi
  rw [Eighth.root_eight (by positivity), show (96:ℕ) = 8*12 by decide,
    pow_mul, Eighth.root_eight (by norm_num)]
  exact atom_below h z t i j hi

private theorem row9 : Eighth.Stage 9 119 :=
  advance row8 23 4 5 5 9 40 61
    (2217856 / 1000000) (4877405 / 1000000) (6059224 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width5]; norm_num)

private theorem row10 : Eighth.Stage 10 142 :=
  advance row9 23 4 5 6 10 56 98
    (2423094 / 1000000) (5816400 / 1000000) (7402053 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width5, width6]; norm_num)

private theorem row11 : Eighth.Stage 11 165 :=
  advance row10 23 4 6 6 12 86 146
    (2647325 / 1000000) (6936169 / 1000000) (9042476 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width6]; norm_num)

private theorem row12 : Eighth.Stage 12 188 :=
  advance row11 23 4 6 6 14 122 218
    (2892306 / 1000000) (8271515 / 1000000) (11046446 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width6]; norm_num)

private theorem row13 : Eighth.Stage 13 211 :=
  advance row12 23 5 6 7 17 174 333
    (3159958 / 1000000) (9863940 / 1000000) (13494530 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width6, width7]; norm_num)

private theorem row14 : Eighth.Stage 14 234 :=
  advance row13 23 5 6 7 20 247 497
    (3452377 / 1000000) (11762939 / 1000000) (16485153 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width6, width7]; norm_num)

private theorem row15 : Eighth.Stage 15 257 :=
  advance row14 23 5 7 7 24 360 741
    (3771857 / 1000000) (14027531 / 1000000) (20138549 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7]; norm_num)

private theorem row16 : Eighth.Stage 16 280 :=
  advance row15 23 5 7 8 29 511 1168
    (4120901 / 1000000) (16728101 / 1000000) (24601601 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7, width8]; norm_num)

private theorem row17 : Eighth.Stage 17 303 :=
  advance row16 23 5 7 8 34 727 1742
    (4502246 / 1000000) (19948583 / 1000000) (30053744 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7, width8]; norm_num)

private theorem row18 : Eighth.Stage 18 327 :=
  advance row17 24 5 8 8 41 1092 2600
    (4918880 / 1000000) (23789070 / 1000000) (36714176 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width8]; norm_num)

private theorem row19 : Eighth.Stage 19 352 :=
  advance row18 25 5 8 8 48 1553 3880
    (5374069 / 1000000) (28368925 / 1000000) (44850676 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width8]; norm_num)

private theorem row20 : Eighth.Stage 20 378 :=
  advance row19 26 5 8 9 58 2208 6115
    (5871380 / 1000000) (33830490 / 1000000) (54790366 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width8, width9]; norm_num)

private theorem row21 : Eighth.Stage 21 405 :=
  Refined.advance row20 27 6 8 9 72 2982 8561
    (6332095 / 1000000) (39316011 / 1000000) (64828313 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width6, width8, width9]; norm_num)

private theorem row22 : Eighth.Stage 22 433 :=
  Refined.advance row21 28 6 9 9 86 4467 12737
    (6913793 / 1000000) (46827538 / 1000000) (79075005 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width6, width9]; norm_num)

private theorem row23 : Eighth.Stage 23 462 :=
  Refined.advance row22 29 6 9 10 102 6337 19800
    (7548928 / 1000000) (55774181 / 1000000) (96452555 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width6, width9, width10]; norm_num)

private theorem row24 : Eighth.Stage 24 493 :=
  Refined.advance row23 31 6 9 10 121 8990 29459
    (8242410 / 1000000) (66430126 / 1000000) (117649002 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width6, width9, width10]; norm_num)

private theorem row25 : Eighth.Stage 25 525 :=
  Refined.advance row24 32 6 9 10 145 12752 43829
    (8999598 / 1000000) (79121945 / 1000000) (143503586 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width6, width9, width10]; norm_num)

private theorem row26 : Eighth.Stage 26 558 :=
  Refined.advance row25 33 6 10 10 172 18901 65209
    (9826345 / 1000000) (94238601 / 1000000) (175039984 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width6, width10]; norm_num)

private theorem row27 : Eighth.Stage 27 592 :=
  Refined.advance row26 34 6 10 11 205 26814 101854
    (10729042 / 1000000) (112243373 / 1000000) (213506830 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width6, width10, width11]; norm_num)

private theorem row28 : Eighth.Stage 28 627 :=
  Refined.advance row27 35 6 10 11 245 38038 151539
    (11714664 / 1000000) (133688049 / 1000000) (260427165 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width6, width10, width11]; norm_num)

private theorem row29 : Eighth.Stage 29 663 :=
  Refined.advance row28 36 7 10 11 299 53961 225462
    (12790831 / 1000000) (159229842 / 1000000) (317658728 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width7, width10, width11]; norm_num)

private theorem row30 : Eighth.Stage 30 701 :=
  Refined.advance row29 38 7 11 12 357 80365 349944
    (13965860 / 1000000) (189651526 / 1000000) (387467519 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width7, width11, width12]; norm_num)

private theorem row31 : Eighth.Stage 31 740 :=
  Refined.advance row30 39 7 11 12 425 114007 520652
    (15248833 / 1000000) (225885429 / 1000000) (472617514 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width7, width11, width12]; norm_num)

private theorem row32 : Eighth.Stage 32 780 :=
  Refined.advance row31 40 7 11 12 507 161731 774634
    (16649666 / 1000000) (269042008 / 1000000) (576480102 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width7, width11, width12]; norm_num)

private theorem row33 : Eighth.Stage 33 821 :=
  Refined.advance row32 41 7 11 13 604 229433 1199870
    (18179186 / 1000000) (320443873 / 1000000) (703167567 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width7, width11, width13]; norm_num)

private theorem row34 : Eighth.Stage 34 863 :=
  Refined.advance row33 42 7 12 13 720 339544 1785185
    (19849216 / 1000000) (381666331 / 1000000) (857695913 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width7, width12, width13]; norm_num)

private theorem row35 : Eighth.Stage 35 907 :=
  Refined.advance row34 44 7 12 13 858 481681 2656026
    (21672663 / 1000000) (454585656 / 1000000) (1046183463 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width7, width12, width13]; norm_num)

private theorem row36 : Eighth.Stage 36 952 :=
  Refined.advance row35 45 7 12 13 1023 683319 3951676
    (23663620 / 1000000) (541436595 / 1000000) (1276093101 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width7, width12, width13]; norm_num)

private theorem row37 : Eighth.Stage 37 998 :=
  Refined.advance row36 46 8 12 14 1288 969364 6104165
    (25837477 / 1000000) (644880854 / 1000000) (1556527760 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width8, width12, width14]; norm_num)

private theorem row38 : Eighth.Stage 38 1045 :=
  Refined.advance row37 47 8 13 14 1535 1431658 9081869
    (28211036 / 1000000) (768088674 / 1000000) (1898590837 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width8, width13, width14]; norm_num)

private theorem row39 : Eighth.Stage 39 1093 :=
  Refined.advance row38 48 8 13 14 1830 2030968 13512144
    (30802641 / 1000000) (914835984 / 1000000) (2315825813 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width8, width13, width14]; norm_num)

private theorem row40 : Eighth.Stage 40 1143 :=
  Refined.advance row39 50 8 13 15 2182 2881156 20818201
    (33632323 / 1000000) (1089620127 / 1000000) (2824752492 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width8, width13, width15]; norm_num)

private theorem row41 : Eighth.Stage 41 1194 :=
  Refined.advance row40 51 8 13 15 2601 4087244 30973638
    (36721954 / 1000000) (1297797683 / 1000000) (3445521072 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width8, width13, width15]; norm_num)

private theorem row42 : Eighth.Stage 42 1246 :=
  Refined.advance row41 52 8 14 15 3101 6019913 46083052
    (40095414 / 1000000) (1545748637 / 1000000) (4202709970 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width8, width14, width15]; norm_num)

private theorem row43 : Eighth.Stage 43 1299 :=
  Refined.advance row42 53 8 14 16 3697 8539923 70841817
    (43778777 / 1000000) (1841071903 / 1000000) (5126298961 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width8, width14, width16]; norm_num)

private theorem row44 : Eighth.Stage 44 1353 :=
  Refined.advance row43 54 9 14 16 4655 12114841 105399539
    (47800512 / 1000000) (2192818204 / 1000000) (6252856188 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width9, width14, width16]; norm_num)

private theorem row45 : Eighth.Stage 45 1408 :=
  Refined.advance row44 55 9 15 16 5549 17797189 156815046
    (52191703 / 1000000) (2611767455 / 1000000) (7626986018 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width9, width15, width16]; norm_num)

private theorem row46 : Eighth.Stage 46 1465 :=
  Refined.advance row45 57 9 15 16 6615 25247313 233311824
    (56986290 / 1000000) (3110759125 / 1000000) (9303095094 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width9, width15, width16]; norm_num)

private theorem row47 : Eighth.Stage 47 1523 :=
  Refined.advance row46 58 9 15 17 7887 35816151 357985445
    (62221332 / 1000000) (3705085732 / 1000000) (11347546478 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width9, width15, width17]; norm_num)

private theorem row48 : Eighth.Stage 48 1582 :=
  Refined.advance row47 59 9 15 17 9402 50809237 532616221
    (67937291 / 1000000) (4412961509 / 1000000) (13841287203 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width9, width15, width17]; norm_num)

private theorem row49 : Eighth.Stage 49 1642 :=
  Refined.advance row48 60 9 16 17 11209 74474203 792434561
    (74178346 / 1000000) (5256080612 / 1000000) (16883053248 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width9, width16, width17]; norm_num)

private theorem row50 : Eighth.Stage 50 1703 :=
  Refined.advance row49 61 9 16 18 13363 105650029 1213704572
    (80992735 / 1000000) (6260281976 / 1000000) (20593278849 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width9, width16, width18]; norm_num)

private theorem row51 : Eighth.Stage 51 1765 :=
  Refined.advance row50 62 9 16 18 15930 149876442 1805768229
    (88433128 / 1000000) (7456341202 / 1000000) (25118864905 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width9, width16, width18]; norm_num)

private theorem row52 : Eighth.Stage 52 1829 :=
  Refined.advance row51 64 10 16 18 19843 212616581 2686649597
    (96557032 / 1000000) (8880913723 / 1000000) (30638995314 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width10, width16, width18]; norm_num)

private theorem row53 : Eighth.Stage 53 1894 :=
  Refined.advance row52 65 10 17 18 23656 311057363 3997238371
    (105427238 / 1000000) (10577658187 / 1000000) (37372231484 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width10, width17, width18]; norm_num)

private theorem row54 : Eighth.Stage 54 1960 :=
  Refined.advance row53 66 10 17 19 28202 441269837 6112509477
    (115112305 / 1000000) (12598574450 / 1000000) (45585165955 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width10, width17, width19]; norm_num)

private theorem row55 : Eighth.Stage 55 2027 :=
  Refined.advance row54 67 10 17 19 33621 625990868 9094285112
    (125687090 / 1000000) (15005597210 / 1000000) (55602977736 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width10, width17, width19]; norm_num)

private theorem row56 : Eighth.Stage 56 2095 :=
  Refined.advance row55 68 10 17 19 40082 888038416 13530616516
    (137233327 / 1000000) (17872494107 / 1000000) (67822307286 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width10, width17, width19]; norm_num)

theorem finish {p q : ℕ} (last : Eighth.Stage 56 p) (h : p ≤ 8*q) : Staged.Bound 7 q := by
  intro u z hz t i b hi
  have aux := last u z hz t i b hi
  rw [show (56:ℕ) = 8*7 by decide, pow_mul, Eighth.root_eight (by positivity)] at aux
  refine aux.trans ?_
  apply (pow_le_pow_iff_left₀ (pow_nonneg (Eighth.root_nonneg _) _) (by positivity)
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [Eighth.eighth_pow (by norm_num), ← pow_mul, Nat.mul_comm q 8]
  exact pow_le_pow_right₀ (by norm_num) h

theorem bound7 : Staged.Bound 7 262 := finish row56 (by decide)

/- The eighth moment uses the same first 49 rows. -/
private theorem width20 : binSpan (2*20) = 4161301 := by decide +kernel
private theorem width21 : binSpan (2*21) = 8426117 := by decide +kernel
private theorem width22 : binSpan (2*22) = 17051900 := by decide +kernel

private theorem row57 : Eighth.Stage 57 2164 :=
  Refined.advance row56 69 10 18 20 47785 1296868878 20661472254
    (149840258 / 1000000) (21287126473 / 1000000) (82726960910 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width10, width18, width20]; norm_num)

private theorem row58 : Eighth.Stage 58 2235 :=
  Refined.advance row57 71 10 18 20 56967 1839754289 30740454506
    (163605324 / 1000000) (25354142000 / 1000000) (100907066352 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width10, width18, width20]; norm_num)

private theorem row59 : Eighth.Stage 59 2307 :=
  Refined.advance row58 72 11 18 20 71300 2609898272 45736118493
    (178634917 / 1000000) (30198181862 / 1000000) (123082438031 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width11, width18, width20]; norm_num)

private theorem row60 : Eighth.Stage 60 2380 :=
  Refined.advance row59 73 11 18 20 85001 3702434086 68046896782
    (195045203 / 1000000) (35967700574 / 1000000) (150131077033 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width11, width18, width20]; norm_num)

private theorem row61 : Eighth.Stage 61 2454 :=
  Refined.advance row60 74 11 19 21 101336 5398356597 103775315355
    (212963019 / 1000000) (42839515654 / 1000000) (183123934265 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width11, width19, width21]; norm_num)

private theorem row62 : Eighth.Stage 62 2529 :=
  Refined.advance row61 75 11 19 21 120809 7658175680 154398501780
    (232526854 / 1000000) (51024226519 / 1000000) (223367313173 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width11, width19, width21]; norm_num)

private theorem row63 : Eighth.Stage 63 2605 :=
  Refined.advance row62 76 11 19 21 144025 10863983084 229716452994
    (253887920 / 1000000) (60772668694 / 1000000) (272454590899 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width11, width19, width21]; norm_num)

private theorem row64 : Eighth.Stage 64 2683 :=
  Refined.advance row63 78 11 19 22 171702 15411781263 349922375749
    (277211318 / 1000000) (72383601129 / 1000000) (332329305698 / 1000000)
    (by unfold Refined.Plan; decide) (by unfold Price; rw [width11, width19, width22]; norm_num)

theorem bound8 : Staged.Bound 8 336 := Eighth.finish row64 (by decide)

end Early

theorem order7 : Staged.Bound 7 262 := Early.bound7

theorem order8 : Staged.Bound 8 336 := Early.bound8

#print axioms order7
#print axioms order8
end CollatzDeltaOne.Positive.Windows.Refined
end
