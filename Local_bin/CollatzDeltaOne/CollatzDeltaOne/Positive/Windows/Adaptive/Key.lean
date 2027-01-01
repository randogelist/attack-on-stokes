import CollatzDeltaOne.Positive.Windows.Dyadic.Density

/-!
The lifted middle weights form one orbit under multiplication by
three. The reduced initial coefficient ensures that this orbit
does not contain a multiple of four.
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


theorem orbit {h j g : ℕ} (hg : 2 ≤ g) {s : ℤ} (hs : ¬ (4:ℤ) ∣ s)
    (v : ℕ → ℤ) (u : ℕ → Res h)
    (he : ∀ p : ℕ, (2:ℤ)^(2*g) * ((u p).val:ℤ) =
      3^j*(s*3^p) + v p * 3^(h+1)) :
    (∀ p : ℕ, (v p : ZMod (2^(2*g))) = (v 0 : ZMod (2^(2*g))) * 3^p) ∧
    ¬ (4:ℤ) ∣ (((v 0 : ZMod (2^(2*g))).val):ℤ) := by
  have hd (p : ℕ) : (2:ℤ)^(2*g) ∣ 3^j*(s*3^p) + v p * 3^(h+1) :=
    ⟨_,(he p).symm⟩
  have h0 := hd 0
  rw [pow_zero,mul_one] at h0
  constructor
  · intro p
    have hm : (2:ℤ)^(2*g) ∣ v p - v 0 * 3^p := by
      apply cancel_odd (odd_three (h+1))
      rw [show (3:ℤ)^(h+1)*(v p - v 0*3^p) =
        (3^j*(s*3^p)+v p*3^(h+1)) - (3^j*s + v 0*3^(h+1))*3^p by ring]
      exact dvd_sub (hd p) (dvd_mul_of_dvd_left h0 _)
    have hcast : ((v p - v 0*3^p : ℤ) : ZMod (2^(2*g))) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      push_cast
      exact hm
    push_cast at hcast
    exact sub_eq_zero.mp hcast
  · intro hdiv
    have h4 : (4:ℤ) ∣ (2:ℤ)^(2*g) :=
      pow_dvd_pow (2:ℤ) (show 2 ≤ 2*g by omega)
    have hcast : ((2^(2*g):ℕ):ℤ) ∣ v 0 - (((v 0 : ZMod (2^(2*g))).val):ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
    push_cast at hcast
    have hv := dvd_add (h4.trans hcast) hdiv
    rw [sub_add_cancel] at hv
    have hj := dvd_sub (h4.trans h0) (dvd_mul_of_dvd_left hv ((3:ℤ)^(h+1)))
    rw [add_sub_cancel_right] at hj
    exact hs (cancel_odd (s := 2) (odd_three j) hj)

end CollatzDeltaOne.Positive.Windows.Adaptive
end
