import CollatzDeltaOne.PrimeTransfer.Prices.NarrowCap
import CollatzDeltaOne.PrimeTransfer.Prices.SliceSplit
import CollatzDeltaOne.PrimeTransfer.Prices.Truncation
import CollatzDeltaOne.PrimeTransfer.Prices.PairedMoments
import CollatzDeltaOne.Positive.Windows.Weighted.Density
import CollatzDeltaOne.PrimeTransfer.Prices.TightCount

/-! Quadratic transfer through the cap. Retain the second moment in the
central band after removing large offsets. Use the first moment for
the removed words and the outer band. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private theorem log_budget {n : ℝ} (hn : 18000000000000000000 ≤ n) :
    8 * Real.log n - 216 * Real.log 2 ≤ (49/100) * n * (1 / 206500000)^2 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity : (0:ℝ) < 18000000000000000000) hn
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < n / 2^64)
  rw [Real.log_div hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at he
  linarith only [hn, Real.log_two_lt_d9, he]

private theorem small_log_budget {n : ℝ} (hn : 12270000000000000000 ≤ n) :
    8 * Real.log n - 216 * Real.log 2 ≤ (49/100) * n * (1 / 172310000)^2 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity : (0:ℝ) < 12270000000000000000) hn
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < n / 2^64)
  rw [Real.log_div hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at he
  linarith only [hn, Real.log_two_lt_d9, he]

private theorem narrow_tilt {n s d u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/100)
    (hs : 0 ≤ s) (hsn : s ≤ n) (hd : n*u ≤ d)
    (hb : 8 * Real.log n - 216 * Real.log 2 ≤ (49/100) * n * u^2) :
    8 * Real.log n - 216 * Real.log 2 + s * Real.log ((1+(1+u)^2)/(2*(1+u))) ≤ d * Real.log (1+u) := by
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

/-- A fixed factor in the outer estimate buys a narrower central band.
It is included explicitly in the sum of errors. -/
private theorem from_tilt_7 {n s i : ℕ} {a : ℝ} (hn : 0 < (n:ℝ)) (ha : 0 < a)
    (h : 8 * Real.log n - 216 * Real.log 2 + (s:ℝ) * Real.log ((1+a^2)/(2*a)) ≤
      (2*(i:ℝ)-(s:ℝ)) * Real.log a) :
    (n:ℝ)^8 * ((slice s i).card:ℝ) ≤ (2:ℝ)^(s+216) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a^2)^i)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (CollatzUniformPrefixBound.tilt s i (sq_nonneg a))
    (by positivity : 0 ≤ (n:ℝ)^8)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
  linarith only [h]

theorem outer_tail {n s i : ℕ} (hn : 18000000000000000000 ≤ n) (hs : s ≤ n)
    (hfar : (2:ℝ) * ((n:ℝ)/413000000) < |2*(i:ℝ)-(s:ℝ)|) :
    (n:ℝ)^8 * ((slice s i).card:ℝ) ≤ (2:ℝ)^(s+216) := by
  let u := (1:ℝ) / 206500000
  let a := 1+u
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 < a := by unfold a; positivity
  have hn' : (18000000000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity : (0:ℝ) < 18000000000000000000) hn'
  have hd : (n:ℝ)*u ≤ |2*(i:ℝ)-(s:ℝ)| := by
    refine le_trans (le_of_eq ?_) hfar.le
    unfold u
    ring
  have h : 8 * Real.log n - 216 * Real.log 2 + (s:ℝ) * Real.log ((1+a^2)/(2*a)) ≤
      |2*(i:ℝ)-(s:ℝ)| * Real.log a :=
    narrow_tilt hu (by norm_num [u]) (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) hd (log_budget hn')
  by_cases hp : 0 ≤ 2*(i:ℝ)-(s:ℝ)
  · rw [abs_of_nonneg hp] at h
    exact from_tilt_7 hn0 ha h
  · have he : (1+(a⁻¹)^2)/(2*a⁻¹) = (1+a^2)/(2*a) := by
      field_simp <;> ring
    refine from_tilt_7 hn0 (inv_pos.mpr ha) ?_
    rw [he, Real.log_inv]
    rw [abs_of_neg (lt_of_not_ge hp)] at h
    exact h.trans_eq (by ring)

private theorem small_outer_tail {n s i : ℕ} (hn : 12270000000000000000 ≤ n) (hs : s ≤ n)
    (hfar : (2:ℝ) * ((n:ℝ)/344620000) < |2*(i:ℝ)-(s:ℝ)|) :
    (n:ℝ)^8 * ((slice s i).card:ℝ) ≤ (2:ℝ)^(s+216) := by
  let u := (1:ℝ) / 172310000
  let a := 1+u
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 < a := by unfold a; positivity
  have hn' : (12270000000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity : (0:ℝ) < 12270000000000000000) hn'
  have hd : (n:ℝ)*u ≤ |2*(i:ℝ)-(s:ℝ)| := by
    refine le_trans (le_of_eq ?_) hfar.le
    unfold u
    ring
  have h : 8 * Real.log n - 216 * Real.log 2 + (s:ℝ) * Real.log ((1+a^2)/(2*a)) ≤
      |2*(i:ℝ)-(s:ℝ)| * Real.log a :=
    narrow_tilt hu (by norm_num [u]) (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) hd (small_log_budget hn')
  by_cases hp : 0 ≤ 2*(i:ℝ)-(s:ℝ)
  · rw [abs_of_nonneg hp] at h
    exact from_tilt_7 hn0 ha h
  · have he : (1+(a⁻¹)^2)/(2*a⁻¹) = (1+a^2)/(2*a) := by
      field_simp <;> ring
    refine from_tilt_7 hn0 (inv_pos.mpr ha) ?_
    rw [he, Real.log_inv]
    rw [abs_of_neg (lt_of_not_ge hp)] at h
    exact h.trans_eq (by ring)

private theorem fourier_sq (h : ℕ) (p s : Res h → ℝ) (E B : ℝ)
    (hE : (3 : ℝ)^(h+1) * (∑ x, p x ^ 2) ≤ E^2)
    (hs : ∀ a : Res h, a * 3^h ≠ 0 → ‖cyclicFT s a‖ ≤ B) :
    (3:ℝ)^(h+1) * (∑ x, diff h (cyclicConv p s) x ^ 2) ≤ (3 * E * B)^2 := by
  have point (a : Res h) :
      ‖cyclicFT (diff h (cyclicConv p s)) a‖^2 ≤
        (3 * B)^2 * ‖cyclicFT p a‖^2 := by
    rw [cyclicFT_diff]
    by_cases ha : a * 3^h = 0
    · rw [if_pos ha, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · rw [if_neg ha, cyclicFT_conv, norm_mul, norm_mul, Complex.norm_ofNat]
      calc
        _ ≤ (3 * (‖cyclicFT p a‖ * B))^2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hs a ha) (norm_nonneg _)) (by norm_num)) 2
        _ = _ := by ring
  have hprefix : ∑ a, ‖cyclicFT p a‖ ^ 2 ≤ E ^ 2 := by
    rw [cyclicFT_parseval]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hE
  calc
    _ = ∑ a, ‖cyclicFT (diff h (cyclicConv p s)) a‖^2 := by
      rw [cyclicFT_parseval, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ∑ a, (3 * B)^2 * ‖cyclicFT p a‖^2 := sum_le_sum (fun a _ => point a)
    _ = (3 * B)^2 * ∑ a, ‖cyclicFT p a‖^2 := (mul_sum _ _ _).symm
    _ ≤ (3 * B)^2 * E^2 := mul_le_mul_of_nonneg_left hprefix (sq_nonneg _)
    _ = _ := by ring

def C : ℝ := (1001/100)^7 * 2^249
def boost : ℝ := 1586000000000

private def size (n h : ℕ) (f : Res h → ℝ) (x : Res h) : ℝ :=
  (n:ℝ)^7 * (3:ℝ)^h * |diff h f x|

private theorem central_layer {n a b h i L : ℕ}
    (hL : 100000 ≤ L) (hn : L ≤ n) (hab : a+b=n) (ha : a=n/5) (hi : i ≤ h)
    (hi' : |2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ)))
    (hj' : |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ)))
    (htr : 10^19 ≤ n) :
    (∑ x, size n h (Split.part a h i (Truncation.kept n b (h-i))) x ^ 2) ≤ (3:ℝ)^(h+1) * ((1/340)*C*2^n)^2 := by
  let S := Truncation.kept n b (h-i)
  have hn' : 100000 ≤ (n:ℝ) := by exact_mod_cast (show 100000 ≤ n by omega)
  have he : (a:ℝ)+(b:ℝ) = (n:ℝ) := by exact_mod_cast hab
  have ha' : (n:ℝ) ≤ 5*((a:ℝ)+1) := by exact_mod_cast (show n ≤ 5*(a+1) by omega)
  have hw : (n:ℝ)/(L:ℝ) ≤ (n:ℝ)/100000 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by exact_mod_cast hL)
  have hmod : (3:ℝ)^(h+1) ≤ (2:ℝ)^b / 2^20 := by
    have hh' : 1000*(h+1)+12575 ≤ 503*n := by
      rw [Nat.cast_sub hi] at hj'
      have h' : (1000:ℝ)*((h:ℝ)+1)+12575 ≤ 503*(n:ℝ) := by
        linarith only [hn',he,hw,(abs_le.mp hi').2,(abs_le.mp hj').2]
      exact_mod_cast h'
    have hh₂ := Peak.modulus (n := n-25) (b := b-20) (h := h) (by omega) (by omega)
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_right hh₂ (by norm_num : (0:ℝ) ≤ 2^20)).trans_eq ?_
    rw [← pow_add, Nat.sub_add_cancel (by omega : 20 ≤ b)]
  have hr : (n:ℝ) ≤ (1001/100)*((i:ℝ)+1) := by
    linarith only [hn',ha',hw,(abs_le.mp hi').1]
  have hn0 : (0:ℝ) < n := by linarith
  have hc : 0 < C := by unfold C; positivity
  have hs (z : Res h) (hz : z * 3^h ≠ 0) :
      ‖cyclicFT (sMass a h i (h-i)) z‖ ≤ C * 2^a / (n:ℝ)^7 := by
    rw [le_div_iff₀ (by positivity), mul_comm _ ((n:ℝ)^7)]
    have hb := paired7 h z hz a i (h-i) (by omega)
    rw [coeff, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 7)
      (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ (1001/100)^7)).trans_eq
      (by unfold C; ring)
  have he' : (3:ℝ)^(h+1) * (∑ x, diff h (Split.part a h i S) x ^ 2) ≤
      (3 * ((1/340) * (2:ℝ)^b) * (C * 2^a / (n:ℝ)^7))^2 :=
    fourier_sq h (massAt S (pMap a b h)) (sMass a h i (h-i))
      ((1/340) * (2:ℝ)^b) (C * 2^a / (n:ℝ)^7)
      (Truncation.kept_energy htr ha hab (h-i) hmod) hs
  have hp : (2:ℝ)^n = 2^a * 2^b := by rw [← pow_add, hab]
  calc
    _ = ((n:ℝ)^14 * (3:ℝ)^h / 3) *
        ((3:ℝ)^(h+1) * (∑ x, diff h (Split.part a h i S) x ^ 2)) := by
      simp only [size, mul_pow, sq_abs, ← mul_sum]
      rw [pow_succ (3:ℝ) h]
      ring
    _ ≤ ((n:ℝ)^14 * (3:ℝ)^h / 3) *
        (3 * ((1/340) * (2:ℝ)^b) * (C * 2^a / (n:ℝ)^7))^2 :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by rw [hp, pow_succ (3:ℝ) h]; field_simp <;> ring

private theorem outer_layer {n a b h i L : ℕ}
    (hL : 1000 ≤ L) (hn : L^2 ≤ n)
    (tail : ∀ {s i : ℕ}, s ≤ n → (2:ℝ) * ((n:ℝ)/(L:ℝ)) < |2*(i:ℝ)-(s:ℝ)| →
      (n:ℝ)^8 * ((slice s i).card:ℝ) ≤ 2^(s+216)) (hab : a+b=n)
    (hout : ¬ (|2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ)) ∧
      |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ)))) :
    (n:ℝ)^7 * defect h (layer a b h i) ≤ 4 * (2:ℝ)^(n+216) / (L:ℝ)^2 := by
  have hc : (n:ℝ)^8 * (((slice a i).card:ℝ) * (slice b (h-i)).card) ≤ (2:ℝ)^(n+216) := by
    by_cases h₁ : |2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ))
    · have h₂ : 2*((n:ℝ)/(L:ℝ)) < |2*((h-i:ℕ):ℝ)-(b:ℝ)| :=
        lt_of_not_ge (fun e => hout ⟨h₁,e⟩)
      rw [mul_left_comm, show (2:ℝ)^(n+216) = 2^a*2^(b+216) by rw [← pow_add, ← Nat.add_assoc, hab]]
      exact mul_le_mul (slice_bound _ _) (tail (by omega : b ≤ n) h₂)
        (by positivity) (by positivity)
    · rw [← mul_assoc, show (2:ℝ)^(n+216) = 2^(a+216)*2^b by rw [← pow_add, show a+216+b = n+216 by omega]]
      exact mul_le_mul (tail (by omega : a ≤ n) (lt_of_not_ge h₁))
        (slice_bound _ _) (by positivity) (by positivity)
  have hLn : 1 ≤ L^2 := one_le_pow₀ (by omega)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hLn.trans hn
  have hs : (L:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < L := by omega
  rw [le_div_iff₀ (by positivity)]
  have he : 0 ≤ defect h (layer a b h i) := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ (n:ℝ)^7 * defect h (layer a b h i) * (n:ℝ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (n:ℝ)^8 * defect h (layer a b h i) := by ring
    _ ≤ (n:ℝ)^8 * (4 * (((slice a i).card:ℝ) * (slice b (h-i)).card)) :=
      mul_le_mul_of_nonneg_left (layer_basic a b h i) (by positivity)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc (by norm_num)

private theorem three_lifts (a b q : ℕ) (hq : 0 < q) :
    (if a ≡ b [MOD q] then (1:ℝ) else 0) =
      (if b ≡ a [MOD q*3] then (1:ℝ) else 0) +
      (if b ≡ a+q [MOD q*3] then (1:ℝ) else 0) +
      (if b ≡ a+q*2 [MOD q*3] then (1:ℝ) else 0) := by
  let f (s : ℕ) : ℝ := if b ≡ a+q*s [MOD q*3] then 1 else 0
  calc
    _ = ∑ s ∈ range 3, f s := by
      by_cases h : a ≡ b [MOD q]
      · let r := (b/q + 2*(a/q))%3
        have hr : r < 3 := Nat.mod_lt _ (by decide)
        have hu : b/q ≡ a/q+r [MOD 3] := by
          have hm : 3*(a/q) ≡ 0 [MOD 3] :=
            Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
          have hs := (Nat.mod_modEq (b/q + 2*(a/q)) 3).add_left (a/q)
          rw [show a/q + (b/q + 2*(a/q)) = b/q + 3*(a/q) by ring] at hs
          have ht := hm.add_left (b/q)
          rw [Nat.add_zero] at ht
          exact (hs.trans ht).symm
        have hb := (hu.mul_left' q).add_left (b%q)
        rw [Nat.mod_add_div, Nat.mul_add, ← Nat.add_assoc,
          show b%q = a%q from h.symm, Nat.mod_add_div] at hb
        have hz (s : ℕ) (hs : s ∈ range 3) (hne : s ≠ r) : f s = 0 := by
          unfold f
          apply if_neg
          intro he
          have hm := Nat.ModEq.add_left_cancel' a (he.symm.trans hb)
          exact hne ((Nat.ModEq.mul_left_cancel' (ne_of_gt hq) hm).eq_of_lt_of_lt
            (mem_range.mp hs) hr)
        rw [if_pos h, sum_eq_single_of_mem r (mem_range.mpr hr) hz]
        unfold f
        rw [if_pos hb]
      · rw [if_neg h]
        symm
        refine sum_eq_zero ?_
        intro s _
        unfold f
        apply if_neg
        intro he
        have hm : q*s ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q s)
        have ha := hm.add_left a
        rw [Nat.add_zero] at ha
        exact h ((he.of_dvd (dvd_mul_right q 3)).trans ha).symm
    _ = _ := by
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
      simp only [f, Nat.mul_zero, Nat.add_zero, Nat.mul_one]

/-- The odd extension selects the lift translated by +3^j. -/
private theorem odd_lift (a b j : ℕ) :
    2*a ≡ 2*b+3^j [MOD 3^j*3] ↔ b ≡ a+3^j [MOD 3^j*3] := by
  have hc : Nat.Coprime (3^j*3) 2 := by
    rw [← pow_succ]
    exact (show Nat.Coprime 3 2 by decide).pow_left _
  have hx : 2*(a+3^j)+3^j ≡ 2*a [MOD 3^j*3] := by
    have hm : 3^j*3 ≡ 0 [MOD 3^j*3] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    rw [show 2*(a+3^j)+3^j = 2*a + 3^j*3 by ring]
    simpa only [Nat.add_zero] using hm.add_left (2*a)
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_right_cancel' _ (h.symm.trans hx.symm))
  · intro h
    exact (((h.mul_left 2).add_right (3^j)).trans hx).symm

private theorem freq_slice (d j a : ℕ) :
    (freq d j (a : Res j) : ℝ) =
      ∑ w ∈ CollatzUniformPrefixBound.slice d j,
        if offset w ≡ a [MOD 3^j*3] then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have he (w : Word d) : (offset w : Res j) = (a : Res j) ↔
      offset w ≡ a [MOD 3^j*3] := by
    rw [ZMod.natCast_eq_natCast_iff, pow_succ]
  unfold freq
  exact congrArg (fun s : Finset (Word d) => (s.card : ℝ))
    (by ext w; simp only [mem_filter, mem_univ, true_and, CollatzUniformPrefixBound.mem_slice, he])

private def gainPoint (d j y : ℕ) : Res j := ((2^d*y+3^j : ℕ) : Res j)

private theorem triple_indicator (P : Prop) [Decidable P] :
    (if P then (3:ℝ) else 0) = 3 * (if P then 1 else 0) := by
  rw [mul_ite, mul_one, mul_zero]

private theorem lift_balance (a b c : ℝ) :
    3*b - (a+b+c) = 2*b - c - a := by ring

private theorem gain_eq (d j y : ℕ) :
    gain d j y = diff j (fun z => (freq d j z : ℝ)) (gainPoint d j y) := by
  have h₁ : gainPoint d j y + 3^j = ((2^d*y+3^j*2 : ℕ) : Res j) := by
    unfold gainPoint
    push_cast
    ring
  have h₂ : gainPoint d j y + 2*3^j = ((2^d*y : ℕ) : Res j) := by
    calc
      _ = ((2^d*y+3^j*3 : ℕ) : Res j) := by
        unfold gainPoint
        push_cast
        ring
      _ = ((2^d*y+3^(j+1) : ℕ) : Res j) :=
        congrArg (fun q : ℕ => ((2^d*y+q : ℕ) : Res j)) (pow_succ (3:ℕ) j).symm
      _ = _ := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  unfold diff
  rw [h₁, h₂]
  unfold gainPoint
  simp only [freq_slice]
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  unfold gain
  refine sum_congr rfl ?_
  intro w _
  simp only [pow_succ' (2:ℕ) d, Nat.mul_assoc 2 (2^d) y, pow_succ (3:ℕ) j,
    odd_lift, three_lifts (2^d*y) (offset w) (3^j) (by positivity)]
  rw [triple_indicator]
  exact lift_balance _ _ _

private theorem transport {m y j : ℕ} (d : ℕ) (hb : Narrow.Fits m (j+1)) (hy : m*3^40 ≤ y)
    (g : Res j → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ w ∈ starts m y, (3:ℝ)^wt w / 2^m * g (gainPoint d j (point y w))) ≤
      cap m / 3^(j+1) * ∑ x, g x := by
  refine (Narrow.cap_sum hb hy (fun z => g (gainPoint d j z)) (fun _ => hg _) ?_).trans ?_
  · intro z
    apply congrArg g
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (((Nat.mod_modEq z (3^(j+1))).mul_left (2^d)).add_right (3^j))
  apply mul_le_mul_of_nonneg_left _ (by unfold cap; positivity)
  have hi : Set.InjOn (gainPoint d j) ↑(range (3^(j+1))) := by
    intro a ha b hb he
    unfold gainPoint at he
    have hm := Nat.ModEq.add_right_cancel' (3^j)
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
    have hc : Nat.Coprime (3^(j+1)) (2^d) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  calc
    _ = ∑ x ∈ (range (3^(j+1))).image (gainPoint d j), g x := by
      rw [sum_image hi]
    _ ≤ ∑ x : Res j, g x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)

private def chargeWith (gainFactor : ℝ) (m y : ℕ) : ℝ := gainFactor^2 * mass (good m) y + cap m

theorem mass_pos (m y : ℕ) : 0 ≤ mass (good m) y := by
  unfold mass
  exact sum_nonneg fun w _ => by split <;> positivity

private theorem cap_le (gainFactor : ℝ) (m y : ℕ) : cap m ≤ chargeWith gainFactor m y :=
  le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (mass_pos m y))

private def cost (m y n h : ℕ) (f : Res h → ℝ) : ℝ :=
  ∑ w ∈ starts m y, (3:ℝ)^wt w / 2^m * size n h f (gainPoint n h (point y w))

private theorem cost_split {a b h i : ℕ} (m y n : ℕ) {S T : Finset (Word b)}
    (hu : S ∪ T = slice b (h-i)) (hd : Disjoint S T) :
    cost m y n h (layer a b h i) ≤
      cost m y n h (Split.part a h i T) + cost m y n h (Split.part a h i S) := by
  have hdiff (x : Res h) :
      diff h (layer a b h i) x =
        diff h (Split.part a h i T) x + diff h (Split.part a h i S) x := by
    simp only [diff, Split.decompose (a := a) (h := h) (i := i) hu hd]
    ring
  unfold cost
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro w _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold size
  rw [hdiff, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

private theorem weighted_sq {gainFactor : ℝ} (hl : 0 < gainFactor) {m y n h : ℕ} (hb : Narrow.Fits m (h+1)) (hy : m*3^40 ≤ y)
    (f : Res h → ℝ) (hs : (∑ x, size n h f x ^ 2) ≤ (3:ℝ)^(h+1) * ((1/340)*C*2^n)^2) :
    cost m y n h f ≤ (1/680) * C * 2^n * chargeWith gainFactor m y / gainFactor := by
  let R : ℝ := (1/340)*C*2^n
  let X (w : Word m) := size n h f (gainPoint n h (point y w))
  let W (w : Word m) := (3:ℝ)^wt w / 2^m
  have hr : 0 < R := by unfold R C; positivity
  have he : (∑ w ∈ starts m y, W w * X w ^ 2) ≤ cap m * R^2 := by
    refine (transport n hb hy (fun x => size n h f x ^ 2) (fun _ => sq_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left hs
      (by unfold cap; positivity : 0 ≤ cap m / (3:ℝ)^(h+1))).trans_eq
        (by unfold R; field_simp <;> ring)
  have hw : (∑ w ∈ starts m y, W w) = mass (good m) y := by
    simp only [starts, sum_filter, W, mass]
  apply le_of_mul_le_mul_left _ (show 0 < 2*gainFactor*R by positivity)
  calc
    _ ≤ ∑ w ∈ starts m y, (W w * (gainFactor*R)^2 + W w * X w ^ 2) := by
      change 2*gainFactor*R * (∑ w ∈ starts m y, W w * X w) ≤ _
      rw [mul_sum]
      apply sum_le_sum
      intro w _
      have hW : 0 ≤ W w := by unfold W; positivity
      nlinarith only [mul_nonneg hW (sq_nonneg (gainFactor*R - X w))]
    _ = mass (good m) y * (gainFactor*R)^2 + ∑ w ∈ starts m y, W w * X w ^ 2 := by
      rw [sum_add_distrib, ← sum_mul, hw]
    _ ≤ mass (good m) y * (gainFactor*R)^2 + cap m * R^2 := add_le_add le_rfl he
    _ = _ := by unfold chargeWith R; field_simp <;> ring

private theorem weighted_abs (gainFactor : ℝ) {m y n h L : ℕ} (hb : Narrow.Fits m (h+1)) (hy : m*3^40 ≤ y)
    (f : Res h → ℝ) (hs : (n:ℝ)^7 * defect h f ≤ 4 * (2:ℝ)^(n+216) / (L:ℝ)^2) :
    cost m y n h f ≤ chargeWith gainFactor m y * (4 * (2:ℝ)^(n+216) / (L:ℝ)^2) := by
  refine (transport n hb hy (size n h f) (by intro x; unfold size; positivity)).trans ?_
  have hc : 0 ≤ cap m := by unfold cap; positivity
  calc
    _ = cap m / 3 * ((n:ℝ)^7 * defect h f) := by
      unfold size defect
      rw [← mul_sum, pow_succ (3:ℝ) h]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul ((show cap m / 3 ≤ cap m by linarith).trans (cap_le gainFactor m y))
      hs (mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _))
      (hc.trans (cap_le gainFactor m y))

private theorem layers_le {m n y a b : ℕ} (hy : m*3^40 ≤ y) (hab : a+b=n) :
    (n:ℝ)^7 * 2^(n+1) * (cut m n y - cut m (n+1) y) ≤
      ∑ h ∈ range (n+1), ∑ i ∈ range (h+1), cost m y n h (layer a b h i) := by
  subst n
  let d := a+b
  have hcut : cut m d y - cut m (d+1) y =
      ∑ j ∈ range (d+1), ∑ w ∈ starts m y, (3:ℝ)^wt w / 2^m *
        ((3:ℝ)^j / 2^(d+1) * (-gain d j (point y w))) := by
    rw [cut_eq m d y hy, cut_eq m (d+1) y hy, ← sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl ?_
    intro w _
    rw [← mul_sub, ← mul_sum, ← neg_sub, mass_step d (point y w)]
    simp only [mul_neg, sum_neg_distrib]
  rw [hcut, mul_sum]
  refine sum_le_sum ?_
  intro h _
  unfold cost
  conv_rhs => rw [Finset.sum_comm]
  rw [mul_sum]
  refine sum_le_sum ?_
  intro w _
  let x := gainPoint d h (point y w)
  have hg : -gain d h (point y w) ≤ ∑ i ∈ range (h+1), |diff h (layer a b h i) x| := by
    refine (neg_le_abs _).trans ?_
    simp only [gain_eq, d, x, diff, freq_layers, mul_sum, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  calc
    _ = (3:ℝ)^wt w / 2^m * ((d:ℝ)^7 * 3^h * (-gain d h (point y w))) := by
      unfold d
      field_simp <;> ring
    _ ≤ (3:ℝ)^wt w / 2^m *
        ((d:ℝ)^7 * 3^h * ∑ i ∈ range (h+1), |diff h (layer a b h i) x|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity)
    _ = _ := by simp only [mul_sum, size, x, d]

private theorem aggregate {gainFactor : ℝ} (hl : 0 < gainFactor) {L n m y : ℕ} (hb : Narrow.Fits m (n+1)) (hy : m*3^40 ≤ y)
    (hL : 100000 ≤ L) (hn : 100*L ≤ n) (hs : L^2 ≤ n) (htr : 10^19 ≤ n)
    (tail : ∀ {s i : ℕ}, s ≤ n → (2:ℝ) * ((n:ℝ)/(L:ℝ)) < |2*(i:ℝ)-(s:ℝ)| →
      (n:ℝ)^8 * ((slice s i).card:ℝ) ≤ 2^(s+216)) :
    (n:ℝ)^5 * (cut m n y - cut m (n+1) y) ≤
      chargeWith gainFactor m y * ((8*2^216 + (41/13600)*C/gainFactor) / (L:ℝ)^2) := by
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : 0 ≤ chargeWith gainFactor m y := (show 0 ≤ cap m by unfold cap; positivity).trans (cap_le gainFactor m y)
  have hpos : 0 < L := by omega
  let a := n/5
  let b := n-a
  have hab : a+b=n := Nat.add_sub_of_le (Nat.div_le_self n 5)
  let w := (n:ℝ)/(L:ℝ)
  let A := (1/680) * C * 2^n * chargeWith gainFactor m y / gainFactor
  let B := chargeWith gainFactor m y * (4 * (2:ℝ)^(n+216) / (L:ℝ)^2)
  let F := fun h i => cost m y n h (layer a b h i)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hw : 100 ≤ w := by
    unfold w
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hn
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : (∑ h ∈ range (n+1), ∑ i ∈ range (h+1), F h i) ≤
      ((n:ℝ)+1)^2 * B + (41/10)*w^2*A := by
    refine Tight.count (A := A) hab hw (by unfold A; positivity) hB F ?_
    intro h hhn i hi
    have hb' : Narrow.Fits m (h+1) := ⟨hb.1, (Nat.mul_le_mul_left 65 (Nat.succ_le_succ hhn)).trans hb.2⟩
    split
    · rename_i he
      let S := Truncation.kept n b (h-i)
      let T := Truncation.dropped n b (h-i)
      have hu : S ∪ T = slice b (h-i) := Truncation.partition n b (h-i)
      have hd : Disjoint S T := Truncation.disjoint n b (h-i)
      refine (cost_split (a := a) (i := i) (h := h) m y n hu hd).trans
        (add_le_add (weighted_abs gainFactor hb' hy _ ?_) (weighted_sq hl hb' hy _ ?_))
      · rw [le_div_iff₀ (by positivity)]
        exact Split.sparse hs hab h i T (Truncation.dropped_le htr (h-i))
      · exact central_layer hL (by omega) hab rfl hi he.1 he.2 htr
    · rename_i he
      rw [add_zero]
      exact weighted_abs gainFactor hb' hy _ (outer_layer (by omega : 1000 ≤ L) hs tail hab he)
  have hp : (0:ℝ) < n := by linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^2 * 2^(n+1) by positivity)
  calc
    _ = (n:ℝ)^7 * 2^(n+1) * (cut m n y - cut m (n+1) y) := by ring
    _ ≤ ((n:ℝ)+1)^2 * B + (41/10)*w^2*A := (layers_le hy hab).trans hh
    _ ≤ (2*(n:ℝ))^2 * B + (41/10)*w^2*A :=
      add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hn']) 2) hB) le_rfl
    _ = _ := by unfold A B w; rw [pow_succ (2:ℝ) n, pow_add (2:ℝ) n 216]; ring

def charge (m y : ℕ) : ℝ := boost^2 * mass (good m) y + cap m

def budget : ℝ := (8*2^216 + (41/13600)*C/boost) / 413000000^2

theorem weighted_free {m n y : ℕ} (hb : Fits m (n+1)) (hy : m*3^40 ≤ y) (hn : 18000000000000000000 ≤ n) :
    cut m n y ≤ cut m (n+1) y + charge m y * (budget / (n:ℝ)^5) := by
  have hb' : Narrow.Fits m (n+1) := ⟨hb.1, by have := hb.2; omega⟩
  have h := aggregate (L := 413000000) (by unfold boost; positivity : 0 < boost) hb' hy (by decide) ((by decide : 100*413000000 ≤ 18000000000000000000).trans hn)
    ((by decide : (413000000)^2 ≤ 18000000000000000000).trans hn)
    ((by decide : 10^19 ≤ 18000000000000000000).trans hn) (by
      intro s i hs hfar
      rw [Nat.cast_ofNat] at hfar
      exact outer_tail hn hs hfar)
  rw [Nat.cast_ofNat] at h
  have hp : 0 < n := (by decide : 0 < 18000000000000000000).trans_le hn
  rw [add_comm (cut m (n+1) y), ← sub_le_iff_le_add, ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_comm _ ((n:ℝ)^5)]
  exact h

#print axioms weighted_free

/- The shorter barrier test allows a different tradeoff between mass and cap. -/
namespace Small
def boost : ℝ := 764200000000
def charge (m y : ℕ) : ℝ := boost^2 * mass (good m) y + cap m

def budget : ℝ := (8*2^216 + (41/13600)*C/boost) / 344620000^2

theorem weighted_free {m n y : ℕ} (hb : Narrow.Fits m (n+1)) (hy : m*3^40 ≤ y) (hn : 12270000000000000000 ≤ n) :
    cut m n y ≤ cut m (n+1) y + charge m y * (budget / (n:ℝ)^5) := by
  have h := aggregate (L := 344620000) (by unfold boost; positivity : 0 < boost) hb hy (by decide) ((by decide : 100*344620000 ≤ 12270000000000000000).trans hn)
    ((by decide : (344620000)^2 ≤ 12270000000000000000).trans hn)
    ((by decide : 10^19 ≤ 12270000000000000000).trans hn) (by
      intro s i hs hfar
      rw [Nat.cast_ofNat] at hfar
      exact small_outer_tail hn hs hfar)
  rw [Nat.cast_ofNat] at h
  have hp : 0 < n := (by decide : 0 < 12270000000000000000).trans_le hn
  rw [add_comm (cut m (n+1) y), ← sub_le_iff_le_add, ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_comm _ ((n:ℝ)^5)]
  exact h

#print axioms weighted_free

end Small
end CollatzDeltaOne.Positive.Windows.Refined
end
