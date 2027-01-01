import CollatzDeltaOne.PrimeTransfer.Prices.Lifts

/-!
Use a different radix at each lifting step. When passing from depth d
to d+1, the quotient goes to a chain at 3T. Choosing q = 3^(d+3)+4
keeps the cost paid at each level on the same scale. The exponent
of the range of indices is now quadratic in the depth.

The first two private lemmas are the unchanged one-step calculations
from PrimeTransfer/Prices/Chain.lean.
-/
namespace CollatzDeltaOne.Positive.Shortcut.Ramp
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4200000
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

def width (d : ℕ) : ℕ := (d+1)*(d+4)/2

theorem width_succ (d : ℕ) : width (d+1) = width d + (d+3) := by
  unfold width
  rw [show (d+1+1)*(d+1+4) = (d+1)*(d+4)+2*(d+3) by ring]
  omega

private theorem bill {k r n T d : ℕ}
    (hk : k < 4*T) (hr : r < 2*T*(3^(d+3)+4))
    (hn : n < 4*(d+1)*(3*T)*3^(d+2)) :
    n+(k+1+r) < 4*(d+1+1)*T*3^(d+3) := by
  have hQ : 9 ≤ (3:ℕ)^(d+3) :=
    Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 2 ≤ d+3 by omega)
  have hT := Nat.mul_le_mul_left T hQ
  rw [Nat.mul_comm T 9] at hT
  have hadd : k+1+r ≤ 4*T*3^(d+3) := by
    rw [show 2*T*(3^(d+3)+4) = 2*(T*3^(d+3))+8*T by ring] at hr
    rw [Nat.mul_assoc 4 T]
    omega
  refine (add_lt_add_of_lt_of_le hn hadd).trans_eq ?_
  rw [show (3:ℕ)^(d+3) = 3^(d+2)*3 from pow_succ _ _]
  ring

theorem chain (d : ℕ) {T s : ℕ} (hs : T = 3^s) (hs₀ : 0 < s) :
    ∃ x : ℕ, x % 3 ≠ 0 ∧ ∀ j < 2*T*3^(width d), ∃ y n : ℕ,
      n < 4*(d+1)*T*3^(d+2) ∧ y ≡ x*2^j [MOD 3*T*T] ∧ orbit n y = 4 := by
  induction d generalizing T s with
  | zero =>
    refine ⟨4,by decide,?_⟩
    intro j hj
    refine ⟨4*2^j,j,?_,Nat.ModEq.rfl,halve _ _⟩
    change j < 2*T*9 at hj
    change j < 4*1*T*9
    omega
  | succ d ih =>
    have ht : 0 < T := by rw [hs]; positivity
    have hu : 3*T = 3^(s+1) := by rw [pow_succ', hs]
    let q : ℕ := 3^(d+3)+4
    have h3 : 3 ∣ 3^(d+3) := dvd_pow_self 3 (by omega : d+3 ≠ 0)
    have ha : (3^(d+3)+1) % 3 ≠ 0 := by omega
    have hq : q = (3^(d+3)+1)+3 := by unfold q; omega
    obtain ⟨p,hp,Hprev⟩ := ih hu (Nat.succ_pos _)
    obtain ⟨x,k,hx,hk,he,hm⟩ := next_seed hs hs₀ hp ha
    rw [← hq] at hm
    refine ⟨x,hx,?_⟩
    intro j hj
    let m := j / (2*T*q)
    let r := j % (2*T*q)
    have hd : 0 < 2*T*q := by unfold q; positivity
    have hr : r < 2*T*q := Nat.mod_lt _ hd
    have hjr : j = 2*T*q*m+r := (Nat.div_add_mod _ _).symm
    have hm' : m < 3^(width d) := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      refine hj.trans_le ?_
      rw [width_succ, pow_add (3:ℕ) (width d) (d+3)]
      calc
        _ = 3^(width d)*(2*T*3^(d+3)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ 4))
    obtain ⟨v,n,hn,hv,ho⟩ := Hprev (2*(3*T)*m) (Nat.mul_lt_mul_of_pos_left hm' (by positivity))
    obtain ⟨z,hz,hzy⟩ := pass_step hs he hm hv
    refine ⟨z*2^r,n+(k+1+r),bill (d := d) hk hr hn,?_,?_⟩
    · rw [hjr, pow_add, ← Nat.mul_assoc x]
      exact hzy.mul_right _
    · rw [orbit_add, orbit_add k.succ r, halve, orbit_succ_first, hz, halve, ho]

theorem reach {s d b y : ℕ} (hs : 0 < s) (hw : s+1 ≤ width d)
    (hb : 2*(d+1) ≤ 3^b) (hy : y % 3 ≠ 0) :
    ∃ z n : ℕ, n < 2*3^(s+(d+2)+b) ∧ z ≡ y [MOD 3^(2*s+1)] ∧ orbit n z = 4 := by
  let T := 3^s
  obtain ⟨x,hx,h⟩ := chain d (show T = 3^s from rfl) hs
  obtain ⟨j,hj,hjy⟩ := from_unit hx hy (show T = 3^s from rfl)
  have hlo : 2*T ≤ 3^(width d) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hw)
    rw [pow_succ']
    exact Nat.mul_le_mul_right T (by decide : 2 ≤ 3)
  have hlim : 4*T*T ≤ 2*T*3^(width d) := by
    rw [show 4*T*T = 2*T*(2*T) by ring]
    exact Nat.mul_le_mul_left _ hlo
  obtain ⟨z,n,hn,hz,ho⟩ := h j (hj.trans_le hlim)
  refine ⟨z,n,hn.trans_le ?_,?_,ho⟩
  · calc
      _ = 2*(T*3^(d+2))*(2*(d+1)) := by ring
      _ ≤ 2*(T*3^(d+2))*3^b := Nat.mul_le_mul_left _ hb
      _ = _ := by
        unfold T
        rw [pow_add (3:ℕ) (s+(d+2)) b, pow_add (3:ℕ) s (d+2)]
        ring
  · rw [two_mul s, pow_succ, pow_add (3:ℕ) s s,
        show 3^s * 3^s * 3 = 3*T*T by unfold T; ring]
    exact hz.trans hjy

#print axioms reach
end CollatzDeltaOne.Positive.Shortcut.Ramp
