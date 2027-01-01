import CollatzDeltaOne.PrimeTransfer.Prices.RefinedMoments

/-!
Low orders need only a cubic loss on the exceptional set. This lets
the cutoff start at 2^20. The final row below seeds the paired increments.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined
namespace Warmup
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
set_option exponentiation.threshold 6000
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

private theorem shallow_rho : (1+pairRho)/2 ≤ (9875:ℝ)/10000 := by
  have ht : (111961:ℝ)/1000000 ≤ Real.sin (π/28) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ π/28 by positivity))
    have hc : (π/28)^3 ≤ (11221/100000:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) _
    linarith only [hc, Real.pi_gt_d6]
  unfold pairRho
  rw [show π/14 = 2*(π/28) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 111961/1000000) ht 2]

private theorem shallow_weight {k i s : ℕ} (hk : k ≤ 20)
    (hi : 2^20 ≤ i) (hs : s ≤ 2*(i/412+1)) :
    (Eighth.root ((i:ℝ)+1))^k ≤
      (10124/10000) * (Eighth.root (((i-s:ℕ):ℝ)+1))^k := by
  have he : (i:ℝ)+1 ≤ (10049/10000) * (((i-s:ℕ):ℝ)+1) := by
    have hc : 10000*((i:ℝ)+1) ≤ 10049*(((i-s:ℕ):ℝ)+1) := by
      exact_mod_cast (show 10000*(i+1) ≤ 10049*(i-s+1) by omega)
    linarith only [hc]
  have hp : ((10049:ℝ)/10000)^k ≤ ((10124:ℝ)/10000)^8 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10049/10000) hk).trans (by norm_num)
  apply (pow_le_pow_iff_left₀ (pow_nonneg (Eighth.root_nonneg _) _)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10124/10000) (pow_nonneg (Eighth.root_nonneg _) _))
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [mul_pow, Eighth.eighth_pow (by positivity), Eighth.eighth_pow (by positivity)]
  refine (pow_le_pow_left₀ (by positivity) he k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

private theorem shallow {i h t j k : ℕ} {C : ℝ} {z : Res h}
    (hz : z * 3^h ≠ 0) (hk : k ≤ 20) (hi : 2^20 ≤ i) (hij : i+j=h)
    (ht : 2*(i/412+1)+2 ≤ t) (hC : 0 ≤ C)
    (hlt : depth (red z t j (fun _ => 0) 0) < i/412)
    (ih : ∀ a < t, ∀ b c : ℕ, b+c=h →
      (Eighth.root ((b:ℝ)+1))^k * coeff h z a b c ≤ C) :
    (Eighth.root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
  let n := i/412+1
  let a := t-2*n
  have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
  have hat : a < t := by omega
  have hd := sum_prodDamp_many h z t j n 1 pairRho_nonneg pairRho_lt_one.le univ
    (fun w _ => shallow_one hz hij ht hlt w)
  rw [pow_one] at hd
  have hs : (∑ w : Word (2*n), prodDamp h z t j w) ≤ 4^n * (9875/10000:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_left shallow_rho (by positivity))
  have hc := coeff_paths h z a i j n
  rw [ha] at hc
  have hA : 0 ≤ (Eighth.root ((i:ℝ)+1))^k := pow_nonneg (Eighth.root_nonneg _) _
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc hA).trans ?_
  calc
    _ ≤ (∑ w : Word (2*n), prodDamp h z t j w) * (10124/10000*C) := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum ?_
      intro w _
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (prodDamp_nonneg h z t j w)
      have hw : wt w ≤ 2*(i/412+1) := wt_le w
      refine (mul_le_mul_of_nonneg_right (shallow_weight hk hi hw)
        (coeff_nonneg h z a (i-wt w) (j+wt w))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih a hat (i-wt w) (j+wt w) (by omega)) (by norm_num)
    _ ≤ 4^n * (9875/10000) * (10124/10000*C) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ C * 4^n := by
      linarith only [mul_nonneg hC (by positivity : (0:ℝ) ≤ 4^n)]

private theorem log_budget {n : ℝ} (hn : 2^21 ≤ n) :
    5 * Real.log n ≤ (33/2000) * n / 412 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^21) hn
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < n / 2^21)
  rw [Real.log_div hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at he
  linarith only [hn, Real.log_two_lt_d9, he]

private theorem narrow_tilt {n s d u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/100)
    (hs : 0 ≤ s) (hsn : s ≤ n) (hd : n*u ≤ d)
    (hb : 5 * Real.log n ≤ (49/100) * n * u^2) :
    5 * Real.log n + s * Real.log ((1+(1+u)^2)/(2*(1+u))) ≤ d * Real.log (1+u) := by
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

private theorem from_tilt {n s i : ℕ} {a : ℝ} (hn : 0 < (n:ℝ)) (ha : 0 < a)
    (h : 5 * Real.log n + (s:ℝ) * Real.log ((1+a^2)/(2*a)) ≤
      (2*(i:ℝ)-(s:ℝ)) * Real.log a) :
    (n:ℝ)^5 * ((CollatzUniformPrefixBound.slice s i).card:ℝ) ≤ (2:ℝ)^s := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a^2)^i)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (CollatzUniformPrefixBound.tilt s i (sq_nonneg a))
    (by positivity : 0 ≤ (n:ℝ)^5)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  linarith only [h]

private theorem upper_full {i t p : ℕ} (hi : 2^20 ≤ i) (ht : t ≤ 2*i)
    (hp : 2*i + 100*t ≤ 200*p) :
    (((2*i:ℕ):ℝ))^5 * ((CollatzUniformPrefixBound.slice t p).card:ℝ) ≤ (2:ℝ)^t := by
  let u := (1:ℝ) / 100
  have hn : (2:ℝ)^21 ≤ ((2*i:ℕ):ℝ) := by exact_mod_cast (show 2^21 ≤ 2*i by omega)
  have hd : ((2*i:ℕ):ℝ)*u ≤ 2*(p:ℝ)-(t:ℝ) := by
    have hh : 2*(i:ℝ)+100*(t:ℝ) ≤ 200*p := by exact_mod_cast hp
    unfold u
    push_cast
    linarith only [hh]
  have hu : 0 < u := by unfold u; positivity
  exact from_tilt (a := 1+u) (lt_of_lt_of_le (by positivity) hn) (by positivity)
    (narrow_tilt hu (by norm_num [u]) (Nat.cast_nonneg t)
      (Nat.cast_le.mpr ht) hd (by unfold u; linarith only [log_budget hn, hn]))

def typical (i l p : ℕ) : Prop := p ≤ l+i/100 ∧ 1000*p ≤ 1199*l

private theorem upper {i l p : ℕ} (hi : 2^20 ≤ i) (hl : l ≤ i)
    (hl' : i ≤ 412*l) (hp : ¬ typical i l p) :
    (((2*i:ℕ):ℝ))^5 * ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) ≤ (2:ℝ)^(2*l) := by
  by_cases hh : l+i/100 < p
  · exact upper_full hi (by omega) (by omega)
  have hn : (2:ℝ)^21 ≤ ((2*i:ℕ):ℝ) := by exact_mod_cast (show 2^21 ≤ 2*i by omega)
  have he : ((2*i:ℕ):ℝ) ≤ 412*((2*l:ℕ):ℝ) := by
    exact_mod_cast (show 2*i ≤ 412*(2*l) by omega)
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
  refine from_tilt (a := 6/5) (lt_of_lt_of_le (by positivity) hn) (by norm_num) ?_
  have hd₀ := (show (0:ℝ) ≤ 199/1000*((2*l:ℕ):ℝ) by positivity).trans hd
  linarith only [log_budget hn, he, hd, mul_le_mul_of_nonneg_left hlow hd₀,
    mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg (α := ℝ) (2*l))]

theorem short {h i t j : ℕ} {z : Res h} {A : ℝ}
    (hi : 2^20 ≤ i) (ht : t ≤ 2*(199*i/250)+1)
    (ha : A ≤ ((i:ℝ)+1)^3) : A * coeff h z t i j ≤ 1 := by
  have hn : A ≤ ((2*i:ℕ):ℝ)^5 := by
    refine ha.trans ((pow_le_pow_left₀ (by positivity)
      (show (i:ℝ)+1 ≤ ((2*i:ℕ):ℝ) by exact_mod_cast (show i+1 ≤ 2*i by omega)) 3).trans ?_)
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 2*i by omega)) (by decide)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^t)
  rw [mul_assoc, one_mul]
  exact (mul_le_mul hn (Adaptive.coeff_card h z t i j)
    (mul_nonneg (coeff_nonneg _ _ _ _ _) (by positivity)) (by positivity)).trans
    (upper_full hi (by omega) (by omega))

theorem tail_charge {i l : ℕ} {A : ℝ} (hi : 2^20 ≤ i) (hl : l ≤ i) (hl' : i ≤ 412*l)
    (hA : A ≤ ((i:ℝ)+1)^3)
    (S : Finset ℕ) (hS : S ⊆ range (2*l+1))
    (hf : ∀ p ∈ S, ¬ typical i l p) :
    A * (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)) ≤ (1/100)*(2:ℝ)^(2*l) := by
  let n : ℝ := ((2*i:ℕ):ℝ)
  have hn : 1000 ≤ n := by unfold n; exact_mod_cast (show 1000 ≤ 2*i by omega)
  have hn' : 0 < n := by linarith
  have ha : A ≤ n^3 := hA.trans (pow_le_pow_left₀ (by positivity)
    (show (i:ℝ)+1 ≤ n by unfold n; exact_mod_cast (show i+1 ≤ 2*i by omega)) 3)
  have hc : (S.card:ℝ) ≤ 2*n := by
    have h := card_le_card hS
    rw [card_range] at h
    unfold n
    exact_mod_cast (show S.card ≤ 2*(2*i) by omega)
  have hs := sum_le_sum (s := S) (fun p hp => upper hi hl hl' (hf p hp))
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hs
  have h2 : (2:ℝ)*n ≤ (1/100)*n^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hn hn'.le,hn']
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
  rw [← mul_assoc, ← pow_add]
  exact (hs.trans (mul_le_mul_of_nonneg_right (hc.trans h2) (by positivity))).trans_eq (by ring)

private theorem small_error {h i j l p : ℕ} {s : ℤ}
    (hij : i+j=h) (hb : 2*|(4:ℤ)^l*s| ≤ 3^(i+1))
    (hl : 2500 ≤ l) (hp : 25*p ≤ 30*l) :
    (2:ℤ)^200 * |3^j*(s*3^p)| ≤ 3^(h+1) := by
  have hpow : (2:ℤ)^200 * 3^p ≤ 4^l := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (25:ℕ) ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p 25, four_eq, ← pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by decide : (1:ℤ) ≤ 3) hp) (by positivity : (0:ℤ) ≤ 2^(200*25))) ?_
    rw [pow_mul (3:ℤ)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by decide : (3:ℤ)^30 ≤ 2^48) l)
      (by positivity : (0:ℤ) ≤ 2^(200*25))) ?_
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
    (hi : 2^20 ≤ i) (hij : i+j=h) (hl : i/412 ≤ l)
    (hu : l+1 ≤ i) (hf : (2*r)^2+2 ≤ 4*(l+1))
    (hr : 0 < r) (hsr : 2*r ≤ 2^(2*g-3))
    (hg : 2 ≤ g) (htop : 2*g ≤ 70) (hC : 1 ≤ C)
    (hM : 0 < M) (hmax : M ≤ 5^8) (hpow : R^k ≤ M^8)
    (hd : 3*M^2*(binSpan (2*g):ℝ)^2 ≤ 16*(r:ℝ)*(989/1000)^2*2^(2*g))
    (hbound : ∀ a ≤ l+1+i/100+2*g, a ≤ i ∧ (i:ℝ)+1 ≤ R * (((i-a:ℕ):ℝ)+1))
    (hb : red z (t+2*g+2*(l+1)) j (fun _ => 0) 0 = 4^l*s)
    (hs : ¬ (4:ℤ) ∣ s)
    (hA : (root ((i:ℝ)+1))^k ≤ ((i:ℝ)+1)^3)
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
  have hx (p : ℕ) (hp : 25*p ≤ 30*l) : (2:ℤ)^200 * |3^j*(s*3^p)| ≤ 3^(h+1) := by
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
  k ≤ 20 ∧ 20 ≤ m ∧ 2 ≤ a ∧ 2*a ≤ 70 ∧ 2 ≤ b ∧ 2*b ≤ 70 ∧ 2 ≤ g ∧ 2*g ≤ 70 ∧
  0 < u ∧ 2*u ≤ 2^(2*a-3) ∧ 0 < v ∧ 2*v ≤ 2^(2*b-3) ∧ 0 < w ∧ 2*w ≤ 2^(2*g-3) ∧
  (2*u)^2+2 ≤ 4*(2^m/412+1) ∧ (2*v)^2+2 ≤ 2*2^m+4 ∧ (2*w)^2+2 ≤ 3*2^m+4

theorem build {k p : ℕ} (m a middle g u v w : ℕ) (A B M : ℝ)
    (bounds : Plan k m a middle g u v w)
    (cost : Price k a u (205/100) A ∧ Price k middle v (419/100) B ∧ Price k g w (510/100) M)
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
    · have hi : 2^20 ≤ i := (Nat.pow_le_pow_right (by decide) hm).trans hcut
      let n := 199*i/250
      by_cases ht : 2*n+2 ≤ t
      · let b := red z t j (fun _ => 0) 0
        by_cases hl : depth b < i/412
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
            (hbound : ∀ q ≤ l+1+i/100+2*d, q ≤ i ∧
              (i:ℝ)+1 ≤ R * (((i-q:ℕ):ℝ)+1)) :
            (root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
          obtain ⟨hB,hmax,hpow,he⟩ := hcost
          let r := t-2*d-2*(l+1)
          have hr : r+2*d+2*(l+1)=t := by omega
          have hh := deep (z := z) (l := l) r (reduced b) hi hij (by omega)
            (by omega) hf hs₀ hs₁ hd hd' hC hB hmax hpow he hbound (by rw [hr]; exact hb) hs
            (dominate (k := k) (r := 3) i (by omega)) (ih r (by omega))
          rwa [hr] at hh
        by_cases half : 2*l < i
        · refine step a u (205/100) A ha ha' hu₀ hu₁ (by omega) cost.1 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 100*((i:ℝ)+1) ≤ 205*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 100*(i+1) ≤ 205*(i-q+1) by omega)
          linarith only [he]
        by_cases third : 4*l < 3*i
        · refine step middle v (419/100) B hb₀ hb₁ hv₀ hv₁ (by omega) cost.2.1 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 100*((i:ℝ)+1) ≤ 419*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 100*(i+1) ≤ 419*(i-q+1) by omega)
          linarith only [he]
        · refine step g w (510/100) M hg hg' hw₀ hw₁ (by omega) cost.2.2 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 100*((i:ℝ)+1) ≤ 510*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 100*(i+1) ≤ 510*(i-q+1) by omega)
          linarith only [he]
      · exact (short (z := z) (j := j) hi (by omega : t ≤ 2*(199*i/250)+1)
          (dominate (k := k) (r := 3) i (by omega))).trans hC
    · exact base h z hz t i j hij (lt_of_not_ge hcut)

theorem advance {k p : ℕ} (prev : Stage k p) (m a middle g u v w : ℕ) (A B M : ℝ)
    (bounds : Plan (k+1) m a middle g u v w)
    (cost : Price (k+1) a u (205/100) A ∧ Price (k+1) middle v (419/100) B ∧ Price (k+1) g w (510/100) M) :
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
private theorem atom_below (h : ℕ) (z : Res h) (t i j : ℕ) (hi : i < 2^20) :
    ((i:ℝ)+1) * coeff h z t i j ≤ (Eighth.root 2)^84 := by
  have hroot := Eighth.root_nonneg 2
  rw [coeff, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (transform_le_choose h z t i j)
    (by positivity : 0 ≤ (i:ℝ)+1)).trans ?_
  by_cases hit : i ≤ t
  · have hs : (i:ℝ)+1 ≤ (2:ℝ)^20 := by
      exact_mod_cast (show i+1 ≤ 2^20 from hi)
    have hw : (i:ℝ)+1 ≤ 2 * (((t/2:ℕ):ℝ)+1) := by
      exact_mod_cast (show i+1 ≤ 2 * (t/2+1) by omega)
    have hscale : (i:ℝ)+1 ≤ (Eighth.root 2)^84 * Real.sqrt (((t/2:ℕ):ℝ)+1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc
        _ = ((i:ℝ)+1) * ((i:ℝ)+1) := sq _
        _ ≤ (2:ℝ)^20 * (2 * (((t/2:ℕ):ℝ)+1)) :=
          mul_le_mul hs hw (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← pow_mul (Eighth.root 2), show (84:ℕ)*2 = 8*21 by decide,
            pow_mul (Eighth.root 2) 8, Eighth.root_eight (by norm_num)] <;> norm_num
    calc
      _ ≤ (Eighth.root 2)^84 * Real.sqrt (((t/2:ℕ):ℝ)+1) * (Nat.choose t i : ℝ) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = (Eighth.root 2)^84 * ((Nat.choose t i : ℝ) * Real.sqrt (((t/2:ℕ):ℝ)+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (choose_atom t i) (by positivity)
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hit), Nat.cast_zero, mul_zero]
    positivity

private theorem width4 : binSpan (2*4) = 47 := by decide +kernel
private theorem width5 : binSpan (2*5) = 94 := by decide +kernel
private theorem width6 : binSpan (2*6) = 195 := by decide +kernel
private theorem width7 : binSpan (2*7) = 395 := by decide +kernel
private theorem width8 : binSpan (2*8) = 812 := by decide +kernel
private theorem width9 : binSpan (2*9) = 1669 := by decide +kernel

private theorem row8 : Eighth.Stage 8 84 := by
  refine build 20 4 5 5 7 30 44
    (2050001 / 1000000) (4190002 / 1000000) (5100001 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width5]; norm_num) ?_
  intro h z _ t i j _ hi
  rw [Eighth.root_eight (by positivity)]
  exact atom_below h z t i j hi

private theorem row9 : Eighth.Stage 9 104 :=
  advance row8 20 4 5 6 9 42 70
    (2242453 / 1000000) (5011767 / 1000000) (6251965 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width5, width6]; norm_num)

private theorem row10 : Eighth.Stage 10 124 :=
  advance row9 20 4 5 6 10 60 105
    (2452972 / 1000000) (5994703 / 1000000) (7664129 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width5, width6]; norm_num)

private theorem row11 : Eighth.Stage 11 144 :=
  advance row10 20 4 6 6 12 92 158
    (2683254 / 1000000) (7170416 / 1000000) (9395266 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width6]; norm_num)

private theorem row12 : Eighth.Stage 12 164 :=
  advance row11 20 4 6 6 15 131 237
    (2935155 / 1000000) (8576718 / 1000000) (11517423 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width4, width6]; norm_num)

private theorem row13 : Eighth.Stage 13 184 :=
  advance row12 20 5 6 7 18 188 364
    (3210704 / 1000000) (10258830 / 1000000) (14118923 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width6, width7]; norm_num)

private theorem row14 : Eighth.Stage 14 204 :=
  advance row13 20 5 7 7 21 275 547
    (3512121 / 1000000) (12270848 / 1000000) (17308038 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7]; norm_num)

private theorem row15 : Eighth.Stage 15 224 :=
  advance row14 20 5 7 7 25 394 822
    (3841835 / 1000000) (14677475 / 1000000) (21217495 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7]; norm_num)

private theorem row16 : Eighth.Stage 16 246 :=
  advance row15 22 5 7 8 30 563 1305
    (4202501 / 1000000) (17556102 / 1000000) (26010001 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7, width8]; norm_num)

private theorem row17 : Eighth.Stage 17 269 :=
  advance row16 23 5 7 8 35 805 1961
    (4597027 / 1000000) (20999301 / 1000000) (31885016 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width7, width8]; norm_num)

private theorem row18 : Eighth.Stage 18 293 :=
  advance row17 24 5 8 8 42 1217 2947
    (5028591 / 1000000) (25117799 / 1000000) (39087052 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width8]; norm_num)

private theorem row19 : Eighth.Stage 19 318 :=
  advance row18 25 5 8 9 51 1741 4677
    (5500669 / 1000000) (30044040 / 1000000) (47915848 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width8, width9]; norm_num)

theorem row20 : Eighth.Stage 20 344 :=
  advance row19 26 5 8 9 60 2491 7029
    (6017066 / 1000000) (35936442 / 1000000) (58738852 / 1000000)
    (by unfold Plan; decide) (by unfold Price; rw [width5, width8, width9]; norm_num)

#print axioms row20
end Warmup
end CollatzDeltaOne.Positive.Windows.Refined
end
