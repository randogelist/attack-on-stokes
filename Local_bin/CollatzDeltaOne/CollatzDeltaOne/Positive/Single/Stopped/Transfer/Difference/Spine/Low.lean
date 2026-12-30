import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Units
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Segment

/-!
One free exponent can vary a high digit block, or set a prescribed
low unit while keeping the difference of two existing segments fixed.
-/
namespace CollatzDeltaOne.Positive.Single.Steering
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem slot_unit {t m f H : ℕ} (ht : t < m) (hh : 2*3^m+2 ≤ H)
    {u : ℤ} (hu : u % 3 ≠ 0) :
    ∃ c : ℤ, Segment t 1 f (f+H) c ∧ c ≡ (3:ℤ)^t*u [ZMOD (3:ℤ)^m] := by
  obtain ⟨e,he,hpow⟩ := firstTwist hu f (m-t)
  have hsmall : (3:ℕ)^(m-t) ≤ 3^m :=
    Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (Nat.sub_le m t)
  have hc : (3:ℤ)^t * 2^(f+e) ≡ (3:ℤ)^t * u [ZMOD (3:ℤ)^t * 3^(m-t)] :=
    hpow.mul_left'
  rw [← pow_add (3:ℤ) t (m-t), show t+(m-t) = m by omega] at hc
  exact ⟨(3:ℤ)^t * 2^(f+e),
    singleSlot (Nat.le_add_right f e) (by omega : f+e < f+H), hc⟩

private theorem binary_unit (f : ℕ) : (2:ℤ)^f % 3 ≠ 0 := by
  induction f with
  | zero => norm_num
  | succ f ih =>
    have h₀ : 0 ≤ (2:ℤ)^f % 3 := Int.emod_nonneg _ (by decide)
    have h₁ : (2:ℤ)^f % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    have h : (2:ℤ)^f % 3 = 1 ∨ (2:ℤ)^f % 3 = 2 := by omega
    rw [pow_succ, Int.mul_emod]
    rcases h with h | h <;> rw [h] <;> norm_num

/-- Use binary exponent f as the reference value. The prescribed change
is divisible by 3^(t+1), so the new target at position t is a unit. -/
theorem lowDiff {t m b f H : ℕ} (ht : t < m) (hh : 2*3^(m+b)+2 ≤ H) (z : ℤ) :
    ∃ a b' : ℤ, Segment t 1 f (f+H) a ∧ Segment t 1 f (f+H) b' ∧
      a-b' ≡ (3:ℤ)^m*z [ZMOD (3:ℤ)^(m+b)] := by
  let j := m-t-1
  have hm : m = t+(j+1) := by unfold j; omega
  let u := (2:ℤ)^f + 3 * ((3:ℤ)^j*z)
  have hu : u % 3 ≠ 0 := by
    have h := binary_unit f
    unfold u
    omega
  obtain ⟨a,ha,hc⟩ := slot_unit (f := f) (by omega : t < m+b) hh hu
  refine ⟨a,(3:ℤ)^t * 2^f,ha,singleSlot le_rfl (by omega : f < f+H),?_⟩
  have he : (3:ℤ)^t*u - (3:ℤ)^t*2^f = (3:ℤ)^m*z := by
    unfold u
    rw [hm, pow_add (3:ℤ) t (j+1), pow_succ (3:ℤ) j]
    ring
  rw [← he]
  exact hc.sub_right _

/-- Place the same leading term on both segments. Only the first value
determines which exponent is needed. -/
theorem control {t m n f H lo : ℕ} (ht : t < m) (hh : 2*3^m+2 ≤ H)
    (hlo : lo ≤ f) {u a b : ℤ} (hu : u % 3 ≠ 0)
    (ha : Segment (t+1) n lo f a) (hb : Segment (t+1) n lo f b) :
    ∃ c : ℤ, Segment t (1+n) lo (f+H) (c+a) ∧ Segment t (1+n) lo (f+H) (c+b) ∧
      c+a ≡ (3:ℤ)^t*u [ZMOD (3:ℤ)^m] := by
  obtain ⟨v,hv⟩ := ha.divisible
  have hv' : (u-3*v) % 3 ≠ 0 := by omega
  obtain ⟨c,hc,he⟩ := slot_unit (f := f) ht hh hv'
  have hf : f ≤ f+H := Nat.le_add_right _ _
  refine ⟨c,hc.join ha hlo hf,hc.join hb hlo hf,?_⟩
  have hs : (3:ℤ)^t*(u-3*v) + a = (3:ℤ)^t*u := by
    rw [hv,pow_succ (3:ℤ) t]
    ring
  have h := he.add_right a
  rw [hs] at h
  exact h

end CollatzDeltaOne.Positive.Single.Steering
