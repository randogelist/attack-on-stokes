import CollatzDeltaOne.HarvestTransfer.TwoStep.Spine.Lift

/-! Adapted from CountRoutes PreLean r6, Native.Double, for the
HarvestTransfer project pin. The imported Lifts interface is unchanged.

 Each recursion removes two odd steps. The varying base increases
with the number of pairs left and compensates for the change T ↦ 3T. -/
namespace CollatzDeltaOne.HarvestTransfer.TwoStep
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Shortcut
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def radix (d : ℕ) : ℕ := 506803299 * 3^d + 1
def span (d : ℕ) : ℕ := 85616527959094467^d * 3^(d*d-d)

private theorem radix_form (d : ℕ) :
    ∃ a : ℕ, radix d = a+3 ∧ a % 3 ≠ 0 := by
  have hp : 0 < (3:ℕ)^d := by positivity
  refine ⟨506803299 * 3^d - 2, ?_, ?_⟩
  · unfold radix
    omega
  · omega

private theorem span_succ (d : ℕ) :
    3 * span (d+1) ≤ radix d * radix d * span d := by
  have hd : d ≤ d*d := by
    cases d with
    | zero => exact le_rfl
    | succ b => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have he : (d+1)*(d+1)-(d+1) = d+d+(d*d-d) := by
    rw [show (d+1)*(d+1) = d*d+2*d+1 by ring]
    omega
  have hr : 506803299*3^d ≤ radix d := Nat.le_succ _
  refine le_trans ?_ (Nat.mul_le_mul_right (span d) (Nat.mul_le_mul hr hr))
  unfold span
  rw [he, pow_add (3:ℕ) (d+d) (d*d-d), pow_add (3:ℕ) d d,
      pow_succ (85616527959094467:ℕ) d]
  exact le_of_eq (by ring)

/-- The second quotient is taken from 3m. Cancelling the first
block size gives precisely the index bound for recursion at 3T. -/
private theorem split_index {j T d : ℕ} (ht : 0 < T)
    (hj : j < 2*T*span (d+1)) :
    ∃ m w r b : ℕ, j = 2*T*radix d*m+r ∧ 6*T*m = 2*T*radix d*w+b ∧
      r < 2*T*radix d ∧ b < 2*T*radix d ∧ w < span d := by
  let q := radix d
  have hq : 0 < q := Nat.succ_pos _
  have hx : 0 < 2*T*q := by positivity
  let m := j / (2*T*q)
  let r := j % (2*T*q)
  let w := 3*m / q
  let h := 3*m % q
  have h₁ : j = 2*T*q*m+r := (Nat.div_add_mod _ _).symm
  have h₂ : 3*m = q*w+h := (Nat.div_add_mod _ _).symm
  have hm : q*m < span (d+1) := by
    apply (Nat.mul_lt_mul_left (show 0 < 2*T by positivity)).mp
    rw [← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.le.intro h₁.symm) hj
  have hw : w < span d := by
    by_contra! hle
    have hc : 3*span (d+1) ≤ 3*(q*m) := by
      calc
        _ ≤ q*q*span d := span_succ d
        _ ≤ q*q*w := Nat.mul_le_mul_left _ hle
        _ = q*(q*w) := Nat.mul_assoc _ _ _
        _ ≤ q*(3*m) := Nat.mul_le_mul_left q (Nat.le.intro h₂.symm)
        _ = 3*(q*m) := by ring
    omega
  refine ⟨m,w,r,2*T*h,h₁,?_,Nat.mod_lt _ hx,?_,hw⟩
  · calc
      6*T*m = 2*T*(3*m) := by ring
      _ = 2*T*q*w+2*T*h := by rw [h₂]; ring
  · exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hq) (by positivity)

/-- Keep the 14T reserve in the inequality, including at the base. -/
private theorem cost {d T n k l r b : ℕ}
    (hk : k < 4*(3*T)) (hl : l < 4*(3*T))
    (hr : r < 2*T*radix d) (hb : b < 2*T*radix d)
    (hn : n+14*(3*T) < 3*T*(675737732*d+16)*3^d) :
    n+(k+1+b)+(l+1+r)+14*T < T*(675737732*(d+1)+16)*3^(d+1) := by
  have he : T*(675737732*(d+1)+16)*3^(d+1) =
      3*T*(675737732*d+16)*3^d + 2027213196*(T*3^d) := by rw [pow_succ]; ring
  have hq : 2*T*radix d = 1013606598*(T*3^d)+2*T := by unfold radix; ring
  rw [he]
  rw [hq] at hr hb
  omega

theorem chain (d : ℕ) {T s : ℕ} (hs : T = 3^s) :
    ∃ x : ℕ, x % 3 ≠ 0 ∧ ∀ j < 2*T*span d, ∃ y n : ℕ,
      n+14*T < T*(675737732*d+16)*3^d ∧ y ≡ x*2^j [MOD 3*T*T] ∧ orbit n y = 4 := by
  induction d generalizing T s with
  | zero =>
    refine ⟨4, by decide, ?_⟩
    intro j hj
    refine ⟨4*2^j, j, ?_, Nat.ModEq.rfl, halve _ _⟩
    rw [show span 0 = 1 by decide, Nat.mul_one] at hj
    rw [Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one]
    omega
  | succ d ih =>
    have ht : 0 < T := by rw [hs]; positivity
    have hu : 3*T = 3^(s+1) := by rw [pow_succ', hs]
    obtain ⟨a, hq, ha⟩ := radix_form d
    obtain ⟨p,hp,prev⟩ := ih hu
    obtain ⟨u,k,hu₃,hk,hek,huk⟩ := choose_seed hu (Nat.succ_pos _) hp ha
    obtain ⟨x,l,hx,hl,hel,hxl⟩ := choose_seed hu (Nat.succ_pos _) hu₃ ha
    rw [← hq] at huk hxl
    refine ⟨x,hx,?_⟩
    intro j hj
    obtain ⟨m,w,r,b,hj₁,hj₂,hr,hb,hw⟩ := split_index ht hj
    have hjw : 6*T*w < 2*(3*T)*span d := by
      rw [show 6*T = 2*(3*T) by ring]
      exact Nat.mul_lt_mul_of_pos_left hw (by positivity)
    obtain ⟨v,n,hn,hv,ho⟩ := prev (6*T*w) hjw
    rw [Nat.mul_assoc 3 (3*T) (3*T)] at hv
    obtain ⟨z,hz,hzo⟩ := lift_step (m := w) hs (dvd_refl ((3*T)*(3*T))) hek huk hv ho b
    rw [← hj₂, show (3*T)*(3*T) = 3*(3*T*T) by ring] at hz
    obtain ⟨y,hy,hyo⟩ := lift_step (m := m) hs
      (show 3*T*T ∣ (3*T)*(3*T) from ⟨3, by ring⟩) hel hxl hz hzo r
    rw [← hj₁] at hy
    exact ⟨y, _, cost hk hl hr hb hn, hy, hyo⟩

end CollatzDeltaOne.HarvestTransfer.TwoStep
