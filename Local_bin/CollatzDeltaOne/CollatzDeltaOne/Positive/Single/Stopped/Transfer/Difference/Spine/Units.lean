import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Digits

/-!
Choose powers in a prescribed interval to multiply one ternary unit
to any other. First realize the source unit as a power of two, then
shift the starting exponent of the target window by that power.
-/
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Natural-number window argument from Digits, specialized at b+1
so the representative is a unit even when the final modulus is one. -/
private theorem natural_window {v J : ℕ} (hv : v % 3 ≠ 0) (f : ℕ) :
    ∃ e : ℕ, e < 2*3^J+2 ∧ 2^(f+e) ≡ v [MOD 3^(J+1)] := by
  let M := 3^(J+1)
  let p := fun x : ℕ => 2^f*x % M
  have hm : 0 < M := by unfold M; positivity
  have hi : Set.InjOn p ↑(range M) := by
    intro x hx y hy he
    have hc : Nat.Coprime M (2^f) :=
      ((show Nat.Coprime 3 2 by decide).pow_left (J+1)).pow_right f
    have hh : 2^f*x ≡ 2^f*y [MOD M] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hh).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hall : (range M).image p = range M := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).symm.le
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ hm)
  have hz : v % M ∈ (range M).image p := by
    rw [hall]
    exact mem_range.mpr (Nat.mod_lt v hm)
  obtain ⟨x,_,hx⟩ := mem_image.mp hz
  have he : 2^f*x ≡ v [MOD 3^(J+1)] := hx
  have hu : x % 3 ≠ 0 := by
    intro hd
    have hh : 2^f*x ≡ 0 [MOD 3] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) _)
    exact hv ((he.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero J))).symm.trans hh)
  obtain ⟨k,hk,hc⟩ := reach_bounded hu (J+1)
  rw [Nat.add_sub_cancel] at hk
  refine ⟨k+2,by omega,?_⟩
  rw [pow_add (2:ℕ) f, pow_add (2:ℕ) k, Nat.mul_comm (2^k) (2^2)]
  exact (hc.mul_left (2^f)).trans he

theorem firstTwist {u : ℤ} (hu : u % 3 ≠ 0) (f b : ℕ) :
    ∃ e : ℕ, e < 2*3^b+2 ∧ (2:ℤ)^(f+e) ≡ u [ZMOD (3:ℤ)^b] := by
  let M := (3:ℤ)^(b+1)
  let x := (u % M).toNat
  have hm : 0 < M := by unfold M; positivity
  have hx : (x:ℤ) ≡ u [ZMOD M] := by
    unfold x
    rw [Int.toNat_of_nonneg (Int.emod_nonneg u hm.ne')]
    exact Int.mod_modEq _ _
  have hx3 : x % 3 ≠ 0 := by
    have hd : (3:ℤ) ∣ M := dvd_pow_self 3 (Nat.succ_ne_zero b)
    have h : (x:ℤ) % 3 ≠ 0 := ne_of_eq_of_ne (hx.of_dvd hd).eq hu
    omega
  obtain ⟨e,he,hpow⟩ := natural_window (J := b) hx3 f
  have hcast : (2:ℤ)^(f+e) ≡ (x:ℤ) [ZMOD M] := by
    simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr hpow
  exact ⟨e,he,(hcast.trans hx).of_dvd (pow_dvd_pow (3:ℤ) (Nat.le_succ b))⟩

theorem twist {u v : ℤ} (hu : u % 3 ≠ 0) (hv : v % 3 ≠ 0) (f b : ℕ) :
    ∃ e : ℕ, e < 2*3^b+2 ∧ (2:ℤ)^(f+e)*u ≡ v [ZMOD (3:ℤ)^b] := by
  obtain ⟨h,_,hh⟩ := firstTwist hu 0 b
  rw [Nat.zero_add] at hh
  obtain ⟨e,he,hv'⟩ := firstTwist hv (f+h) b
  rw [show f+h+e = f+e+h by omega, pow_add (2:ℤ) (f+e) h] at hv'
  exact ⟨e,he,(hh.symm.mul_left ((2:ℤ)^(f+e))).trans hv'⟩

end CollatzDeltaOne.Positive.Single.Steering
