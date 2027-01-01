import CollatzDeltaOne.Positive.Windows.Eighth.Induction
import CollatzDeltaOne.Positive.Windows.Eighth.Attenuation

/-!
Both indices count eighths. The coefficient at order j/8 has a
constant at most 2^(p/8). For i below 2^m the previous stage pays
all but one eighth of an order, so only m is added to p.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Eighth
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

def Stage (j p : ℕ) : Prop :=
  ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i b : ℕ, i+b=h →
    (root ((i:ℝ)+1))^j * coeff h z t i b ≤ (root 2)^p

private theorem scale {e p : ℕ} (h : 8*e ≤ p) : (2:ℝ)^e ≤ (root 2)^p := by
  apply (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg (root_nonneg _) _)
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [eighth_pow (by norm_num), ← pow_mul, Nat.mul_comm e 8]
  exact pow_le_pow_right₀ (by norm_num) h

theorem initial : Stage 8 304 := by
  intro h z hz t i b hi
  rw [root_eight (by positivity)]
  exact (show ((i:ℝ)+1) * coeff h z t i b ≤ (2:ℝ)^38 by
    simpa only [pow_one] using Peak.order1 h z hz t i b hi).trans (scale (by decide))

theorem advance_from {j p r e : ℕ} (prev : Stage j p)
    (price : 100 * outsideFive r ≤ (2:ℝ)^e)
    (m : ℕ) (M : ℝ) (hr : j+1 ≤ 8*r) (he : 8*e ≤ m+p)
    (hM : 0 < M) (hpow : (5:ℝ)^(j+1) ≤ M^8)
    (hd : ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t b : ℕ, i+b=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        M * (∑ w ∈ S, prodDamp h z t b w) ≤ (99/100)*4^n) : Stage (j+1) (m+p) := by
  refine coeff_from (j+1) r (2^m) ((root 2)^(m+p)) M hr hM hpow
    (one_le_pow₀ (by decide)) (price.trans (scale he)) ?_ hd
  intro h z hz t i b hij hi
  have hs : root ((i:ℝ)+1) ≤ (root 2)^m := by
    apply (pow_le_pow_iff_left₀ (root_nonneg _) (pow_nonneg (root_nonneg _) _)
      (by decide : (8:ℕ) ≠ 0)).mp
    rw [root_eight (by positivity), eighth_pow (by norm_num)]
    exact_mod_cast (show i+1 ≤ 2^m from hi)
  rw [pow_succ', mul_assoc, pow_add]
  exact mul_le_mul hs (prev h z hz t i b hij)
    (mul_nonneg (pow_nonneg (root_nonneg _) _) (coeff_nonneg h z t i b))
    (pow_nonneg (root_nonneg _) _)

theorem advance {j p r e : ℕ} (prev : Stage j p)
    (price : 100 * outsideFive r ≤ (2:ℝ)^e)
    (m g K : ℕ) (M : ℝ)
    (bounds : j+1 ≤ 8*r ∧ 8*e ≤ m+p ∧ 0 < K ∧ 2 ≤ g ∧ g ≤ 109 ∧ 77 ≤ m ∧
      (K*(2*2^(2*g-3)))^2 ≤ 3*(2^m/7800000))
    (cost : 0 < M ∧ M ≤ 5^8 ∧ (5:ℝ)^(j+1) ≤ M^8 ∧
      Peak.peakCost g K ≤ 917 / (1000 * M)) : Stage (j+1) (m+p) := by
  obtain ⟨hr,he,hK,hg,htop,hm,hlen⟩ := bounds
  obtain ⟨hM,hmax,hpow,avg⟩ := cost
  exact advance_from prev price m M hr he hM hpow (attenuation hK hM hmax hg htop hm hlen avg)

theorem finish {p q : ℕ} (last : Stage 64 p) (h : p ≤ 8*q) : Staged.Bound 8 q := by
  intro u z hz t i b hi
  have aux := last u z hz t i b hi
  rw [show (64:ℕ) = 8*8 by decide, pow_mul, root_eight (by positivity)] at aux
  refine aux.trans ?_
  apply (pow_le_pow_iff_left₀ (pow_nonneg (root_nonneg _) _) (by positivity)
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [eighth_pow (by norm_num), ← pow_mul, Nat.mul_comm q 8]
  exact pow_le_pow_right₀ (by norm_num) h

end CollatzDeltaOne.Positive.Windows.Eighth
end
