import CollatzDeltaOne.HarvestTransfer.TwoStep.Spine.Chain

/-! Adapted from CountRoutes PreLean r6, Native.Double, for the
HarvestTransfer project pin. The imported Lifts interface is unchanged.

 The 1364th-power certificate keeps the large exponents symbolic. -/
namespace CollatzDeltaOne.HarvestTransfer.TwoStep
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Shortcut
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 100000
set_option exponentiation.threshold 50000

def s : ℕ := 540000000000000000001
def depth : ℕ := 23237900060
def cap : ℕ := 15702725882987063936 * 3^540000000023237900061
def budget : ℕ := cap - 14 * 3^540000000000000000001

theorem arithmetic :
    1364*17036583+848 = depth ∧
    48407*17036583+35*848+(depth*depth-depth) = s+6500 ∧
    675737732*depth+16 = 15702725882987063936 ∧
    s+depth = 540000000023237900061 := by
  decide +kernel

/-- Count the last 848 factors too. Discarding them misses the target. -/
private theorem seed_span {t d j r : ℕ}
    (hj : 1364*j+r = d) (he : t+1 ≤ 48407*j+35*r+(d*d-d)) :
    2*3^t ≤ span d := by
  have hb : (3:ℕ)^48407 ≤ 85616527959094467^1364 := by decide +kernel
  have hr : (3:ℕ)^35 ≤ 85616527959094467 := by decide +kernel
  have hl : (3:ℕ)^(48407*j+35*r) ≤ 85616527959094467^d := by
    rw [pow_add, pow_mul (3:ℕ) 48407 j, pow_mul (3:ℕ) 35 r,
      ← hj, pow_add (85616527959094467:ℕ) (1364*j) r, pow_mul (85616527959094467:ℕ) 1364 j]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hb j) (Nat.pow_le_pow_left hr r)
  calc
    2*3^t ≤ 3^(t+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ 3^(48407*j+35*r+(d*d-d)) := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) he
    _ ≤ span d := by
      rw [pow_add (3:ℕ) (48407*j+35*r) (d*d-d)]
      exact Nat.mul_le_mul_right _ hl

theorem covers_span : 2*3^s ≤ span depth :=
  seed_span (j := 17036583) (r := 848) arithmetic.1 (by decide +kernel)

private theorem reach {t d y : ℕ} (h : 2*3^t ≤ span d) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^(2*t+1)] ∧ ∃ n : ℕ,
      n < (675737732*d+16)*3^(t+d) - 14*3^t ∧ orbit n z = 4 := by
  let T := 3^t
  obtain ⟨x,hx,hxj⟩ := CollatzDeltaOne.HarvestTransfer.TwoStep.chain d
    (show T = 3^t from rfl)
  obtain ⟨j,hj,hjy⟩ := Shortcut.from_unit hx hy (show T = 3^t from rfl)
  have lim : 4*T*T ≤ 2*T*span d := by
    rw [show 4*T*T = 2*T*(2*T) by ring]
    exact Nat.mul_le_mul_left _ h
  obtain ⟨z,n,hn,hz,ho⟩ := hxj j (hj.trans_le lim)
  refine ⟨z, ?_, n, ?_, ho⟩
  · rw [two_mul t, pow_succ, pow_add (3:ℕ) t t,
      show 3^t * 3^t * 3 = 3*T*T by unfold T; ring]
    exact hz.trans hjy
  · rw [show (675737732*d+16)*3^(t+d) = T*(675737732*d+16)*3^d by
      unfold T; rw [pow_add]; ring]
    change n < T*(675737732*d+16)*3^d - 14*T
    omega

theorem representatives (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^(2*s+1)] ∧ ∃ n : ℕ, n < budget ∧ orbit n z = 4 := by
  have h := reach covers_span hy
  rw [arithmetic.2.2.1, arithmetic.2.2.2] at h
  exact h

private theorem reserve (i j : ℕ) :
    15702725882987063936 * (3:ℕ)^i - 14 * 3^j < 15702725882987063936 * 3^i :=
  Nat.sub_lt (Nat.mul_pos (by decide) (pow_pos (by decide : 0 < (3:ℕ)) i))
    (Nat.mul_pos (by decide) (pow_pos (by decide : 0 < (3:ℕ)) j))

theorem budget_lt : budget < cap :=
  reserve 540000000023237900061 540000000000000000001


/-- The comparison retains the subtracted reserve in the earlier bound. -/
def previous : ℕ := 265934528401096 * 3^540000000023237900071 - 14 * 3^540000000000000000001

private theorem beats {i j : ℕ} (hj : j ≤ i) :
    15702725882987063936 * (3:ℕ)^i < 265934528401096 * 3^(i+10) - 14 * 3^j := by
  suffices 15702725882987063936 * (3:ℕ)^i + 14 * 3^j < 265934528401096 * 3^(i+10) by omega
  calc
    _ ≤ (15702725882987063936 + 14)*3^i := by
      rw [add_mul]
      exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_right (by decide) hj))
    _ < (265934528401096 * 3^10)*3^i :=
      Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
    _ = _ := by rw [pow_add (3:ℕ) i 10]; ac_rfl

theorem cap_lt_previous : cap < previous :=
  beats (i := 540000000023237900061) (j := 540000000000000000001) (by decide)

end CollatzDeltaOne.HarvestTransfer.TwoStep
