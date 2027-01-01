import CollatzDeltaOne.AveragedPrefixes.Spine.Moduli

/-! A pair of odd hits x < y advances to y < 4x+1. The two gap
inequalities persist, so every strict band above the cutoff 3 has a hit. -/
namespace CollatzDeltaOne.AveragedPrefixes
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem next_odd_hit {x : ℕ} (ho : Odd x) (hx : reachesOne x) :
    reachesOne (4*x+1) := by
  have hh : step x = 3*x+1 := by
    obtain ⟨j, hj⟩ := ho
    unfold step
    split <;> omega
  have h := (settled_next x).mp hx
  rw [hh] at h
  rw [show 4*x+1 = 2*(2*x)+1 by omega, odd_iff,
      show 3*(2*x)+2 = 2*(3*x+1) by omega, double_iff]
  exact h

private theorem hit_between (N d : ℕ) :
    ∀ x y : ℕ, Odd x → reachesOne x → Odd y → reachesOne y →
      x < y → y < 3*x → 4*x+1 < 3*y → x < N → N-x ≤ d →
        (band N).Nonempty := by
  induction d with
  | zero =>
    intro x y _ _ _ _ _ _ _ hx hd
    omega
  | succ d ih =>
    intro x y ox hx oy hy hxy hu hv hN hd
    by_cases h : y < N
    · exact ih y (4*x+1) oy hy ⟨2*x, by omega⟩ (next_odd_hit ox hx)
        (by omega) hv (by omega) h (by omega)
    · exact ⟨x, mem_filter.mpr ⟨mem_range.mpr hN, by omega, ox, hx⟩⟩

theorem band_nonempty (N : ℕ) (hN : 4 ≤ N) : (band N).Nonempty :=
  hit_between N N 3 5 ⟨1, rfl⟩ ⟨7, rfl⟩ ⟨2, rfl⟩ ⟨5, rfl⟩
    (by decide) (by decide) (by decide) hN (Nat.sub_le _ _)

/-- The finite initial part of the interval estimate is automatic. -/
def BandTail (K : ℕ) : Prop :=
  ∀ N : ℕ, K < N → N ≤ K * (band N).card

theorem interval_of_tail {K : ℕ} (h : BandTail K) : IntervalBound K := by
  intro N hN
  rcases le_or_gt N K with hk | hk
  · have hm : 1 ≤ (band N).card := Finset.card_pos.mpr (band_nonempty N hN)
    exact hk.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hm)
  · exact h N hk

theorem band_tail_iff {K : ℕ} (hk : 3 ≤ K) : BandTail K ↔ IntervalBound K :=
  ⟨interval_of_tail, fun h N hN => h N (by omega)⟩

end CollatzDeltaOne.AveragedPrefixes
