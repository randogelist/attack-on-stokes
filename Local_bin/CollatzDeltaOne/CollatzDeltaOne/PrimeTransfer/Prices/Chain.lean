import CollatzDeltaOne.PrimeTransfer.Prices.Lifts

/-!
Repeated odd steps. At precision 3T² the construction at depth d
supplies a representative of x times 2^j for a whole interval of j.
Passing that interval through one more odd step increases its length
by a factor of q while requiring one extra ternary digit on input.
-/
namespace CollatzDeltaOne.Positive.Shortcut
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem next_seed {T s p a : ℕ} (hs : T = 3^s) (hs₀ : 0 < s)
    (hp : p % 3 ≠ 0) (ha : a % 3 ≠ 0) :
    ∃ x k : ℕ, x % 3 ≠ 0 ∧ k < 4*T ∧ 3*x+1 = 2*p*2^k ∧
      x*(a+3) ≡ 3*x+1 [MOD T] := by
  obtain ⟨i,_,hi⟩ := turn ha (by decide : (1:ℕ) % 3 ≠ 0) hs
  have hp' : 2*p % 3 ≠ 0 := by omega
  obtain ⟨k,hk,h⟩ := turn hp' (by omega : (3*2^i+1) % 3 ≠ 0) hs
  have hm := h.of_dvd (dvd_mul_right 3 T)
  change 2*p*2^k % 3 = (3*2^i+1) % 3 at hm
  obtain ⟨x,hx⟩ : ∃ x : ℕ, 3*x+1 = 2*p*2^k := ⟨(2*p*2^k)/3, by omega⟩
  rw [← hx] at h
  have hxw : x ≡ 2^i [MOD T] :=
    Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0) (Nat.ModEq.add_right_cancel' 1 h)
  have he : x*a ≡ 1 [MOD T] := by
    rw [Nat.mul_comm x a]
    exact (hxw.mul_left _).trans (hi.of_dvd (dvd_mul_left T 3))
  refine ⟨x,k,?_,hk,hx,?_⟩
  · have hd : 3 ∣ T := by rw [hs]; exact dvd_pow_self 3 hs₀.ne'
    have h₃ := he.of_dvd hd
    change x*a % 3 = 1 % 3 at h₃
    intro hz
    rw [Nat.mul_mod, hz, Nat.zero_mul] at h₃
    omega
  · rw [show x*(a+3) = 3*x+x*a by ring]
    exact he.add_left _

private theorem pass_step {T s q x k p m v : ℕ} (hs : T = 3^s)
    (hx : 3*x+1 = 2*p*2^k) (hq : x*q ≡ 3*x+1 [MOD T])
    (hv : v ≡ p*2^(2*(3*T)*m) [MOD 3*(3*T)*(3*T)]) :
    ∃ z, H z = v*2^k ∧ z ≡ x*2^(2*T*q*m) [MOD 3*T*T] := by
  obtain ⟨c,hc⟩ := cycle s
  rw [← hs] at hc
  have ht := phase hc hq m
  rw [hx] at ht
  have hv' := hv.of_dvd (show 3*(3*T*T) ∣ 3*(3*T)*(3*T) from ⟨3, by ring⟩)
  have hh : 2*(v*2^k) ≡ 3*(x*2^(2*T*q*m))+1 [MOD 3*(3*T*T)] := by
    refine ((hv'.mul_right (2^k)).mul_left 2).trans ?_
    rw [show 2*(3*T)*m = 6*T*m by ring,
      show 2*(p*2^(6*T*m)*2^k) = 2*p*2^k*2^(6*T*m) by ring]
    exact ht
  have hm := hh.of_dvd (dvd_mul_right 3 (3*T*T))
  change 2*(v*2^k) % 3 = (3*(x*2^(2*T*q*m))+1) % 3 at hm
  obtain ⟨z,hz⟩ : ∃ z : ℕ, 3*z+1 = 2*(v*2^k) := ⟨(2*(v*2^k))/3, by omega⟩
  rw [← hz] at hh
  refine ⟨z, ?_, Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0)
    (Nat.ModEq.add_right_cancel' 1 hh)⟩
  rw [H]
  split <;> omega

private theorem bill {k r n T q d : ℕ} (hq : 0 < q)
    (hk : k < 4*T) (hr : r < 2*T*q)
    (hn : n+4*(3*T)*q < 6*3^d*(3*T)*q) :
    n+(k+1+r)+4*T*q < 6*3^(d+1)*T*q := by
  have ht : T ≤ T*q := by simpa using Nat.mul_le_mul_left T (show 1 ≤ q from hq)
  rw [show 4*(3*T)*q = 12*(T*q) by ring] at hn
  rw [Nat.mul_assoc 2 T q] at hr
  rw [show 6*3^(d+1)*T*q = 6*3^d*(3*T)*q by rw [pow_succ]; ring,
    Nat.mul_assoc 4 T q]
  omega

/-- At each step the quotient is handled by the preceding chain,
and the remainder is paid in ordinary doublings. -/
theorem chain (d : ℕ) {q a T s : ℕ} (hs : T = 3^s) (hs₀ : 0 < s)
    (hq : q = a+3) (ha : a % 3 ≠ 0) :
    ∃ x : ℕ, x % 3 ≠ 0 ∧ ∀ j < 2*T*q^(d+1), ∃ y n : ℕ,
      n+4*T*q < 6*3^d*T*q ∧ y ≡ x*2^j [MOD 3*T*T] ∧ orbit n y = 4 := by
  have hqp : 0 < q := by omega
  induction d generalizing T s with
  | zero =>
    refine ⟨4,by decide,?_⟩
    intro j hj
    refine ⟨4*2^j,j,?_,Nat.ModEq.rfl,halve _ _⟩
    rw [pow_one, Nat.mul_assoc 2 T q] at hj
    rw [pow_zero, Nat.mul_one, Nat.mul_assoc 6 T q, Nat.mul_assoc 4 T q]
    omega
  | succ d ih =>
    have ht : 0 < T := by rw [hs]; positivity
    have hu : 3*T = 3^(s+1) := by rw [pow_succ', hs]
    obtain ⟨p,hp,Hprev⟩ := ih hu (Nat.succ_pos _)
    obtain ⟨x,k,hx,hk,he,hm⟩ := next_seed hs hs₀ hp ha
    rw [← hq] at hm
    refine ⟨x,hx,?_⟩
    intro j hj
    let m := j / (2*T*q)
    let r := j % (2*T*q)
    have hd : 0 < 2*T*q := by positivity
    have hr : r < 2*T*q := Nat.mod_lt _ hd
    have hjr : j = 2*T*q*m+r := (Nat.div_add_mod _ _).symm
    have hm' : m < q^(d+1) := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      exact hj.trans_eq (by rw [pow_succ q (d+1)]; ring)
    obtain ⟨v,n,hn,hv,ho⟩ := Hprev (2*(3*T)*m) (Nat.mul_lt_mul_of_pos_left hm' (by positivity))
    obtain ⟨z,hz,hzy⟩ := pass_step hs he hm hv
    refine ⟨z*2^r,n+(k+1+r),bill hqp hk hr hn,?_,?_⟩
    · rw [hjr, pow_add, ← Nat.mul_assoc x]
      exact hzy.mul_right _
    · rw [orbit_add, orbit_add k.succ r, halve, orbit_succ_first, hz, halve, ho]

/-- Cover all the unit classes at precision 2s+1. The path length
has exponent s+d+b+2 for any positive b and d with bd at least s. -/
theorem chain_reach {s b d y : ℕ} (hs : 0 < s) (hb : 0 < b)
    (hbd : s ≤ b*d) (hy : y % 3 ≠ 0) :
    ∃ z n : ℕ, n < 2*3^(s+d+b+2) ∧ z ≡ y [MOD 3^(2*s+1)] ∧ orbit n z = 4 := by
  let T := 3^s
  let q := 3^b+4
  have ht : 0 < T := by unfold T; positivity
  have h3 : 3 ∣ 3^b := dvd_pow_self 3 hb.ne'
  have ha : (3^b+1) % 3 ≠ 0 := by omega
  have hq : q = (3^b+1)+3 := by unfold q; omega
  obtain ⟨x,hx,h⟩ := chain d (show T = 3^s from rfl) hs hq ha
  obtain ⟨j,hj,hjy⟩ := from_unit hx hy (show T = 3^s from rfl)
  have hlo : T ≤ q^d := by
    refine (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hbd).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  have hlim : 4*T*T ≤ 2*T*q^(d+1) := by
    rw [pow_succ]
    calc
      _ = 2*T*(T*2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hlo
        ((by decide : (2:ℕ) ≤ 4).trans (Nat.le_add_left _ _)))
  obtain ⟨z,n,hn,hz,ho⟩ := h j (hj.trans_le hlim)
  refine ⟨z,n,?_,?_,ho⟩
  · have hu : q ≤ 3^b*3 := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 1 ≤ b from hb)
      unfold q
      rw [pow_one] at hh
      omega
    refine lt_of_le_of_lt (Nat.le_add_right n _) (hn.trans_le ?_)
    refine (Nat.mul_le_mul_left (6*3^d*T) hu).trans_eq ?_
    unfold T
    rw [pow_add (3:ℕ) (s+d+b) 2, pow_add (3:ℕ) (s+d) b, pow_add (3:ℕ) s d]
    ring
  · rw [two_mul s, pow_succ, pow_add (3:ℕ) s s,
        show 3^s * 3^s * 3 = 3*T*T by unfold T; ring]
    exact hz.trans hjy

#print axioms chain_reach
end CollatzDeltaOne.Positive.Shortcut
