import CollatzDeltaOne.CountRoutes.Native.Double.Spine.Chain

/-! The 137th-power certificate keeps the large exponents symbolic. -/
namespace CollatzDeltaOne.CountRoutes.Native.Double
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Shortcut
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

def s : ℕ := 540000000000000000001
def depth : ℕ := 23237900070
def rank : ℕ := 540000000023237900102
def cap : ℕ := 265934528401096 * 3^540000000023237900071
def budget : ℕ := cap - 14 * 3^540000000000000000001

theorem arithmetic :
    137*169619708 ≤ depth ∧
    2122*169619708+(depth*depth-depth) = s+1125205 ∧
    11444*depth+16 = 265934528401096 ∧
    s+depth = 540000000023237900071 ∧ rank-1 = s+depth+30 := by
  decide +kernel

private theorem seed_span {t d j : ℕ}
    (hj : 137*j ≤ d) (he : t+1 ≤ 2122*j+(d*d-d)) :
    2*3^t ≤ span d := by
  have hb : (3:ℕ)^2122 ≤ 24555963^137 := by decide +kernel
  have hl : (3:ℕ)^(2122*j) ≤ 24555963^d := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hb j).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide : 0 < (24555963:ℕ)) hj)
  calc
    2*3^t ≤ 3^(t+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ 3^(2122*j+(d*d-d)) := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) he
    _ ≤ span d := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hl

theorem covers_span : 2*3^s ≤ span depth :=
  seed_span (j := 169619708) arithmetic.1 (by decide +kernel)

private theorem reach {t d y : ℕ} (h : 2*3^t ≤ span d) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^(2*t+1)] ∧ ∃ n : ℕ,
      n < (11444*d+16)*3^(t+d) - 14*3^t ∧ orbit n z = 4 := by
  let T := 3^t
  obtain ⟨x,hx,hxj⟩ := CollatzDeltaOne.CountRoutes.Native.Double.chain d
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
  · rw [show (11444*d+16)*3^(t+d) = T*(11444*d+16)*3^d by
      unfold T; rw [pow_add]; ring]
    change n < T*(11444*d+16)*3^d - 14*T
    omega

theorem representatives (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^(2*s+1)] ∧ ∃ n : ℕ, n < budget ∧ orbit n z = 4 := by
  have h := reach covers_span hy
  rw [arithmetic.2.2.1, arithmetic.2.2.2.1] at h
  exact h

private theorem fit (i : ℕ) :
    265934528401096 * (3:ℕ)^i < 2 * 3^(i+30) := by
  rw [pow_add (3:ℕ) i 30, Nat.mul_comm ((3:ℕ)^i) (3^30), ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)

theorem cap_lt : cap < 2*3^(rank-1) := by
  rw [arithmetic.2.2.2.2, arithmetic.2.2.2.1]
  exact fit 540000000023237900071

private theorem reserve (i j : ℕ) :
    265934528401096 * (3:ℕ)^i - 14 * 3^j < 265934528401096 * 3^i :=
  Nat.sub_lt (Nat.mul_pos (by decide) (pow_pos (by decide : 0 < (3:ℕ)) i))
    (Nat.mul_pos (by decide) (pow_pos (by decide : 0 < (3:ℕ)) j))

theorem budget_lt : budget < cap :=
  reserve 540000000023237900071 540000000000000000001

end CollatzDeltaOne.CountRoutes.Native.Double
