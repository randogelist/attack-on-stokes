import CollatzDeltaOne.Positive.Windows.Quadratic.Moments

/-!
At a deep origin divide out all powers of four. After l+1 pairs
the next d bits sample a dyadic character up to a small real error.
Equality of the dyadic indices forces spacing of the middle weights.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Dyadic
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


private theorem lift_key {h i j l : ℕ} (z : Res h) (t d : ℕ) (s : ℤ)
    (hij : i+j=h)
    (hb : red z (t+d+2*(l+1)) j (fun _ => 0) 0 = 4^l*s) (p : ℕ) :
    ∃ v : ℤ, (2:ℤ)^d * ((z*3^(j+p)*2^t).val:ℤ) =
      3^j*(s*3^p) + v * 3^(h+1) := by
  have he := phaseLift_cast z (t+d+2*(l+1)) j (fun _ => 0) 0
  rw [← red_mul z (show j ≤ h by omega), hb,
    show t+d+2*(l+1) = t+d+2*l+2 by omega, pairPhase_start] at he
  push_cast at he
  rw [pow_add (2:Res h) (t+d) (2*l), pow_mul, show (2:Res h)^2 = 4 by norm_num] at he
  have hu : IsUnit (2 : Res h) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime 2 (3^(h+1))).2
        ((show Nat.Coprime 2 3 by decide).pow_right _)
  have hc : (4:Res h)^l * (3^j * (s:Res h) - z*3^j*2^(t+d)) = 0 := by
    linear_combination he
  have h4 : IsUnit ((4:Res h)^l) := by
    rw [show (4:Res h) = 2^2 by norm_num]
    exact (hu.pow 2).pow l
  have hs := sub_eq_zero.mp (h4.mul_right_eq_zero.mp hc)
  have hv : ((3^(h+1):ℕ):ℤ) ∣
      (2:ℤ)^d * ((z*3^(j+p)*2^t).val:ℤ) - 3^j*(s*3^p) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    push_cast
    rw [← mul_assoc (3^j : Res h), hs, pow_add (3:Res h) j p, pow_add (2:Res h) t d]
    ring
  push_cast at hv
  obtain ⟨v,hv⟩ := hv
  exact ⟨v,by linarith only [hv]⟩

private theorem small_error {h i j l p : ℕ} {s : ℤ}
    (hij : i+j=h) (hb : 2*|(4:ℤ)^l*s| ≤ 3^(i+1))
    (hl : 2048 ≤ l) (hp : 8*p ≤ 9*l) :
    (2:ℤ)^200 * |3^j*(s*3^p)| ≤ 3^(h+1) := by
  have hpow : (2:ℤ)^200 * 3^p ≤ 4^l := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p 8, four_eq, ← pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by decide : (1:ℤ) ≤ 3) hp) (by positivity : (0:ℤ) ≤ 2^(200*8))) ?_
    rw [pow_mul (3:ℤ)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by decide : (3:ℤ)^9 ≤ 2^15) l)
      (by positivity : (0:ℤ) ≤ 2^(200*8))) ?_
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

theorem keys {h i j l g : ℕ} (z : Res h) (t : ℕ) (s : ℤ)
    (hg : 2 ≤ g) (hij : i+j=h) (hl : 2048 ≤ l)
    (hb : red z (t+2*g+2*(l+1)) j (fun _ => 0) 0 = 4^l*s)
    (hs : ¬ (4:ℤ) ∣ s) :
    ∃ v : ℕ → ℤ,
      (∀ p : ℕ, (2:ℤ)^(2*g) * ((z*3^(j+p)*2^t).val:ℤ) =
        3^j*(s*3^p) + v p * 3^(h+1)) ∧
      (∀ p : ℕ, 8*p ≤ 9*l → (2:ℤ)^200 * |3^j*(s*3^p)| ≤ 3^(h+1)) ∧
      (∀ p q : ℕ, q < p → (v p : ZMod (2^(2*g))) = (v q : ZMod (2^(2*g))) →
        2^(2*g-3) ≤ p-q) := by
  choose v hv using lift_key z t (2*g) s hij hb
  refine ⟨v,hv,?_,?_⟩
  · have hc := red_centered z hij (t+2*g+2*(l+1)) (fun _ => 0) 0 0 le_rfl
    rw [hb] at hc
    exact fun _ hp => small_error hij hc hl hp
  · intro p q hpq he
    apply spacing hg hs hpq
    rw [four_eq]
    apply cancel_odd (odd_three j)
    have hd : ((2^(2*g):ℕ):ℤ) ∣ v p - v q :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, he, sub_self])
    push_cast at hd
    have hu := dvd_sub (dvd_mul_right ((2:ℤ)^(2*g)) ((z*3^(j+p)*2^t).val:ℤ))
      (dvd_mul_right ((2:ℤ)^(2*g)) ((z*3^(j+q)*2^t).val:ℤ))
    rw [hv p,hv q] at hu
    have hdiff := dvd_sub hu (dvd_mul_of_dvd_left hd ((3:ℤ)^(h+1)))
    rw [show (3:ℤ)^j*(s*3^p - s*3^q) =
      (3^j*(s*3^p)+v p*3^(h+1) - (3^j*(s*3^q)+v q*3^(h+1))) -
        (v p - v q)*3^(h+1) by ring]
    exact hdiff

end CollatzDeltaOne.Positive.Windows.Dyadic
end
