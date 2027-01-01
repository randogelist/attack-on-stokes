import CollatzDeltaOne.Positive.Windows.Fold.Reflection
import CollatzDeltaOne.Positive.Windows.Eighth.Stage

/-!
Reflection divides the root count by two. With an even coefficient
one root remains, with an odd coefficient there are two and twice
the spacing. Both cases have the same main term.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Fold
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

def price (g K : ℕ) : ℝ :=
  meanCost (charge g) (((K:ℝ)+1) / ((K:ℝ) * ((2^(2*g-3):ℕ):ℝ))) (1/2)

private theorem fold_odd {K : ℕ} (hk : 0 < K) (W : ℕ) (hW : 0 < W) (l : ℕ) (x y : ℝ) (hy : 0 ≤ y) :
    (4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*((2*W:ℕ):ℝ))) * ((2/2)*x+y) ≤
      (4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*(W:ℝ))) * ((1/2)*x+y) := by
  have hp : (0:ℝ) < W := by exact_mod_cast hW
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = (4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*(W:ℝ))) * ((1/2)*x+y/2) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (by linarith)) (by positivity)

/-- A window needs the same spacing estimate at two dyadic widths. -/
def Valid (g K L : ℕ) : Prop :=
  ∀ W : ℕ, (W = 2^(2*g-3) ∨ W = 2*2^(2*g-3)) → ∀ l : ℕ, L ≤ l →
    ∀ S : Finset ℕ, Spaced W S → (∀ p ∈ S, p ≤ 2*l) →
      K * (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ (K+1)*4^l

private theorem peak_valid {g K L : ℕ} (hw : (K*(2*2^(2*g-3)))^2 ≤ 3*L) :
    Valid g K L := by
  intro W he l hl
  have hh : W ≤ 2*2^(2*g-3) := by rcases he with rfl|rfl <;> omega
  exact Peak.spaced_mass_one_peak ((Nat.pow_le_pow_left (Nat.mul_le_mul_left K hh) 2).trans
    (hw.trans (Nat.mul_le_mul_left 3 hl)))

theorem estimate_using {g L K : ℕ} (hk : 0 < K) (hg : 2 ≤ g)
    (hw : Valid g K L) :
    Estimate (charge g) L (((K:ℝ)+1) / ((K:ℝ) * ((2^(2*g-3):ℕ):ℝ))) (1/2) := by
  intro α r l star c hc hs hl S u hin b m h hb h0 F hf hprod
  let W := (2:ℕ)^(2*g-3)
  have hW : 0 < W := by unfold W; positivity
  by_cases he : (2:ℤ) ∣ star
  · simpa only [roots, he, if_true, if_false, card_singleton, show ({1,3} : Finset ℤ).card = 2 by decide, Nat.cast_one, Nat.cast_ofNat] using
      reflected_middle (α := α) (star := star) (l := l) (r := r) hc hg hs W
        ((4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*(W:ℝ)))) (by positivity)
        (by intro p q hlt hd; exact spacing hg hs hlt hd)
        (fun T v hi hv => Peak.card_from hk hW (hw W (.inl rfl) l hl) T v hi hv)
        S u hin b m h hb h0 F hf hprod
  · have eq : 2*W = 2^(2*g-2) := by
      unfold W
      rw [← pow_succ',show 2*g-3+1 = 2*g-2 by omega]
    refine le_trans ?_ (fold_odd hk W hW l ((charge g).value c)
      ((2*g+10:ℕ):ℝ) (by positivity))
    simpa only [roots, he, if_true, if_false, card_singleton, show ({1,3} : Finset ℤ).card = 2 by decide, Nat.cast_one, Nat.cast_ofNat] using
      reflected_middle (α := α) (star := star) (l := l) (r := r) hc hg hs (2*W)
        ((4:ℝ)^l * (((K:ℝ)+1) / ((K:ℝ)*((2*W:ℕ):ℝ)))) (by positivity)
        (by intro p q hlt hd; rw [eq]; exact spacing_odd hg he hlt hd)
        (fun T v hi hv => Peak.card_from hk (by positivity) (hw (2*W) (.inr rfl) l hl) T v hi hv)
        S u hin b m h hb h0 F hf hprod

theorem estimate {g L K : ℕ} (hk : 0 < K) (hg : 2 ≤ g)
    (hw : (K*(2*2^(2*g-3)))^2 ≤ 3*L) :
    Estimate (charge g) L (((K:ℝ)+1) / ((K:ℝ) * ((2^(2*g-3):ℕ):ℝ))) (1/2) := by
  exact estimate_using hk hg (peak_valid hw)

theorem attenuation_using {g m K : ℕ} {M : ℝ} (hK : 0 < K) (hM : 0 < M) (hmax : M ≤ 5^8) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 77 ≤ m)
    (hlen : Valid g K (2^m/7800000))
    (avg : price g K ≤ 917 / (1000 * M)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        M * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  refine Eighth.charged_attenuation (P := charge g) (A := ((K:ℝ)+1) / ((K:ℝ) * ((2^(2*g-3):ℕ):ℝ))) (B := 1/2)
    hM hmax hg htop hm (by positivity) (by norm_num) ?_ ?_ avg
  · intro i hi
    exact estimate_using hK hg (fun W he l hl =>
      hlen W he l ((Nat.div_le_div_right hi).trans hl))
  · intro i hi
    exact (Eighth.early ((Nat.pow_le_pow_right (by decide) hm).trans hi)).trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hmax (by norm_num)))

theorem attenuation {g m K : ℕ} {M : ℝ} (hK : 0 < K) (hM : 0 < M) (hmax : M ≤ 5^8) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 77 ≤ m)
    (hlen : (K*(2*2^(2*g-3)))^2 ≤ 3*(2^m/7800000))
    (avg : price g K ≤ 917 / (1000 * M)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        M * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  exact attenuation_using hK hM hmax hg htop hm (peak_valid hlen) avg

theorem advance {j p r e : ℕ} (prev : Eighth.Stage j p)
    (fee : 100 * outsideFive r ≤ (2:ℝ)^e)
    (m g K : ℕ) (M : ℝ)
    (bounds : j+1 ≤ 8*r ∧ 8*e ≤ m+p ∧ 0 < K ∧ 2 ≤ g ∧ g ≤ 109 ∧ 77 ≤ m ∧
      (K*(2*2^(2*g-3)))^2 ≤ 3*(2^m/7800000))
    (cost : 0 < M ∧ M ≤ 5^8 ∧ (5:ℝ)^(j+1) ≤ M^8 ∧
      price g K ≤ 917 / (1000 * M)) : Eighth.Stage (j+1) (m+p) := by
  obtain ⟨hr,he,hK,hg,htop,hm,hlen⟩ := bounds
  obtain ⟨hM,hmax,hpow,avg⟩ := cost
  exact Eighth.advance_from prev fee m M hr he hM hpow (attenuation hK hM hmax hg htop hm hlen avg)

end CollatzDeltaOne.Positive.Windows.Fold
end
