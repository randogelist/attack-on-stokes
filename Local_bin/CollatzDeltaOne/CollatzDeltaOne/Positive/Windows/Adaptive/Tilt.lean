import CollatzDeltaOne.Positive.Windows.Adaptive.Shallow

/-!
Use two tilts, one relative to the middle length and the other to
the remaining weight. The second also covers the short-word case.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Adaptive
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


private theorem log_budget {n : ℝ} (hn : 2^28 ≤ n) :
    11 * Real.log n ≤ n / (2048 * 18^2) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^28) hn
  have hx : 1 ≤ n / 2^28 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hn
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < n / 2^28)
  rw [Real.log_div hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at he
  linarith only [hx, ht, he]

private theorem tilt_at {n s d u N : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3)
    (hs : 0 ≤ s) (hsn : s ≤ n) (hd : 2*n*u ≤ d)
    (hb : 11 * Real.log N ≤ n * u^2) :
    11 * Real.log N + s * Real.log ((1+(1+u)^2)/(2*(1+u))) ≤ d * Real.log (1+u) := by
  have hn := hs.trans hsn
  have hlow : 3/4 * u ≤ Real.log (1+u) := by
    have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+u)⁻¹)
    rw [Real.log_inv] at ht
    have hi : (1+u)⁻¹ ≤ 1 - 3/4 * u := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hu' hu.le]
    linarith only [ht, hi]
  have hhigh : Real.log ((1+(1+u)^2)/(2*(1+u))) ≤ u^2/2 := by
    refine (Real.log_le_sub_one_of_pos (by positivity : 0 < (1+(1+u)^2)/(2*(1+u)))).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ u^3 by positivity]
  calc
    _ ≤ n * u^2 + n * (u^2/2) :=
      add_le_add hb ((mul_le_mul_of_nonneg_left hhigh hs).trans
        (mul_le_mul_of_nonneg_right hsn (by positivity)))
    _ = (2*n*u) * (3/4*u) := by ring
    _ ≤ _ := mul_le_mul hd hlow (by positivity) ((by positivity : 0 ≤ 2*n*u).trans hd)

private theorem upper_full {i t p : ℕ} (hi : 2^27 ≤ i) (ht : t ≤ 2*i)
    (hp : 2*i + 384*t ≤ 768*p) :
    (((2*i:ℕ):ℝ))^11 * ((CollatzUniformPrefixBound.slice t p).card:ℝ) ≤ (2:ℝ)^t := by
  let u := (1:ℝ) / 768
  have hn : (2:ℝ)^28 ≤ ((2*i:ℕ):ℝ) := by exact_mod_cast (show 2^28 ≤ 2*i by omega)
  have hd : 2*((2*i:ℕ):ℝ)*u ≤ 2*(p:ℝ)-(t:ℝ) := by
    have hh : 2*(i:ℝ)+384*(t:ℝ) ≤ 768*p := by exact_mod_cast hp
    unfold u
    push_cast
    linarith only [hh]
  have hu : 0 < u := by unfold u; positivity
  exact Peak.from_tilt (a := 1+u) (lt_of_lt_of_le (by positivity) hn) (by positivity)
    (tilt_at hu (by norm_num [u]) (Nat.cast_nonneg t)
      (Nat.cast_le.mpr ht) hd (by unfold u; linarith only [log_budget hn, hn]))

def typical (i l p : ℕ) : Prop := p ≤ l+i/384 ∧ 9*p ≤ 10*l

private theorem upper {i l p : ℕ} (hi : 2^27 ≤ i) (hl : l ≤ i)
    (hl' : i ≤ 2048*l) (hp : ¬ typical i l p) :
    (((2*i:ℕ):ℝ))^11 * ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) ≤ (2:ℝ)^(2*l) := by
  by_cases hh : l+i/384 < p
  · exact upper_full hi (by omega) (by omega)
  let u := (1:ℝ) / 18
  have hn : (2:ℝ)^28 ≤ ((2*i:ℕ):ℝ) := by exact_mod_cast (show 2^28 ≤ 2*i by omega)
  have hd : 2*((2*l:ℕ):ℝ)*u ≤ 2*(p:ℝ)-((2*l:ℕ):ℝ) := by
    have hh' : 10*(l:ℝ) ≤ 9*p := by
      exact_mod_cast (show 10*l ≤ 9*p by unfold typical at hp; omega)
    unfold u
    push_cast
    linarith only [hh']
  have hu : 0 < u := by unfold u; positivity
  have he : ((2*i:ℕ):ℝ) ≤ 2048*((2*l:ℕ):ℝ) := by
    exact_mod_cast (show 2*i ≤ 2048*(2*l) by omega)
  exact Peak.from_tilt (a := 1+u) (lt_of_lt_of_le (by positivity) hn) (by positivity)
    (tilt_at hu (by norm_num [u]) (Nat.cast_nonneg (2*l))
      le_rfl hd (by unfold u; linarith only [log_budget hn, he]))

theorem coeff_card (h : ℕ) (z : Res h) (t i j : ℕ) :
    coeff h z t i j * (2:ℝ)^t ≤ ((CollatzUniformPrefixBound.slice t i).card:ℝ) := by
  have he : ∀ u : Res h, ‖ZMod.stdAddChar u‖ = 1 := by
    intro u
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  rw [coeff, div_mul_cancel₀ _ (by positivity), sMass_ft_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [he, sum_const, nsmul_eq_mul, mul_one, le_refl]

theorem short {h i t j : ℕ} {z : Res h} {A : ℝ}
    (hi : 2^27 ≤ i) (ht : t ≤ 2*(199*i/250)+1)
    (ha : A ≤ ((i:ℝ)+1)^8) : A * coeff h z t i j ≤ 1 := by
  have hn : A ≤ ((2*i:ℕ):ℝ)^11 := by
    refine ha.trans ((pow_le_pow_left₀ (by positivity)
      (show (i:ℝ)+1 ≤ ((2*i:ℕ):ℝ) by exact_mod_cast (show i+1 ≤ 2*i by omega)) 8).trans ?_)
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 2*i by omega)) (by decide)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^t)
  rw [mul_assoc, one_mul]
  exact (mul_le_mul hn (coeff_card h z t i j)
    (mul_nonneg (coeff_nonneg _ _ _ _ _) (by positivity)) (by positivity)).trans
    (upper_full hi (by omega) (by omega))

theorem tail_charge {i l : ℕ} {A : ℝ} (hi : 2^27 ≤ i) (hl : l ≤ i) (hl' : i ≤ 2048*l)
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

end CollatzDeltaOne.Positive.Windows.Adaptive
end
