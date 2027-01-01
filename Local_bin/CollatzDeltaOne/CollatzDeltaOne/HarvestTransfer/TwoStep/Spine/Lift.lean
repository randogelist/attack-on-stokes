import CollatzDeltaOne.PrimeTransfer.Prices.Lifts

/-! Adapted from CountRoutes PreLean r6, Native.Double, for the
HarvestTransfer project pin. The imported Lifts interface is unchanged.

 The two lifts work at one scale T. Seed selection and the first-order
expansion are adapted from Chain.lean and Lifts.lean in the pinned project.
The cubic expansion preserves one more factor of 3 in the phase. -/
namespace CollatzDeltaOne.HarvestTransfer.TwoStep
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Shortcut
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

theorem choose_seed {T s p a : ℕ} (hs : T = 3^s) (hs₀ : 0 < s)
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

private theorem linear_step (a c n : ℕ) :
    (1+a*c)^n ≡ 1+a*c*n [MOD a*a] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul_right (1+a*c)).trans ?_
    rw [show (1+a*c*n)*(1+a*c) = 1+a*c*(n+1) + a*a*(c*c*n) by ring,
      Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl

private theorem linear_three (T c m : ℕ) :
    (1+3*T*c)^(3*m) ≡ 1+3*T*c*(3*m) [MOD 3*((3*T)*(3*T))] := by
  let a := 3*T
  have hc : (1+a*c)^3 ≡ 1+(3*a)*c [MOD 3*(a*a)] := by
    rw [show (1+a*c)^3 = 1+(3*a)*c + 3*(a*a)*(c^2+T*c^3) by unfold a; ring,
      Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl
  change (1+a*c)^(3*m) ≡ 1+a*c*(3*m) [MOD 3*(a*a)]
  rw [pow_mul, show 1+a*c*(3*m) = 1+(3*a)*c*m by ring]
  exact (hc.pow m).trans ((linear_step (3*a) c m).of_dvd
    (show 3*(a*a) ∣ 3*a*(3*a) from ⟨3, by ring⟩))

/-- The factor 3 on the right and the exponent 3m on the left
both give precision 27T². The seed must be selected modulo 3T. -/
theorem phase_three {T x q c : ℕ} (hc : 4^T = 1+3*T*c)
    (hq : x*q ≡ 3*x+1 [MOD 3*T]) (m : ℕ) :
    (3*x+1)*2^(6*T*m) ≡ 3*(x*2^(2*T*q*m))+1 [MOD 3*((3*T)*(3*T))] := by
  let a := 3*T
  have hu : 2^(2*T) = 1+a*c := by
    rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
    exact hc
  rw [show 6*T*m = 2*T*(3*m) by ring, show 2*T*q*m = 2*T*(q*m) by ring,
    pow_mul (2:ℕ) (2*T), pow_mul (2:ℕ) (2*T), hu]
  refine ((linear_three T c m).mul_left (3*x+1)).trans ?_
  refine Nat.ModEq.trans ?_
    ((((linear_step a c (q*m)).mul_left x).mul_left' 3).add_right 1).symm
  change x*q ≡ 3*x+1 [MOD a] at hq
  have h := ((hq.symm.mul_right (c*m)).mul_left' (3*a)).add_left (3*x+1)
  rw [Nat.mul_assoc 3 a a] at h
  convert h using 1 <;> (try unfold a) <;> ring

/-- Reduce the congruence before dividing by three. The first call
uses M = 9T² and the second uses M = 3T². -/
private theorem divide_step {T s M q x k p m v : ℕ} (hs : T = 3^s)
    (hM : M ∣ (3*T)*(3*T)) (hx : 3*x+1 = 2*p*2^k)
    (hq : x*q ≡ 3*x+1 [MOD 3*T])
    (hv : v ≡ p*2^(6*T*m) [MOD 3*M]) :
    ∃ z, H z = v*2^k ∧ z ≡ x*2^(2*T*q*m) [MOD M] := by
  obtain ⟨c,hc⟩ := cycle s
  rw [← hs] at hc
  have ht := (phase_three hc hq m).of_dvd (Nat.mul_dvd_mul_left 3 hM)
  rw [hx] at ht
  have hh : 2*(v*2^k) ≡ 3*(x*2^(2*T*q*m))+1 [MOD 3*M] := by
    refine ((hv.mul_right (2^k)).mul_left 2).trans ?_
    rw [show 2*(p*2^(6*T*m)*2^k) = 2*p*2^k*2^(6*T*m) by ring]
    exact ht
  have hm := hh.of_dvd (dvd_mul_right 3 M)
  change 2*(v*2^k) % 3 = (3*(x*2^(2*T*q*m))+1) % 3 at hm
  obtain ⟨z,hz⟩ : ∃ z : ℕ, 3*z+1 = 2*(v*2^k) := ⟨(2*(v*2^k))/3, by omega⟩
  rw [← hz] at hh
  refine ⟨z, ?_, Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0)
    (Nat.ModEq.add_right_cancel' 1 hh)⟩
  rw [H]
  split <;> omega

theorem lift_step {T s M q x k p m v n : ℕ} (hs : T = 3^s)
    (hM : M ∣ (3*T)*(3*T)) (hx : 3*x+1 = 2*p*2^k)
    (hq : x*q ≡ 3*x+1 [MOD 3*T])
    (hv : v ≡ p*2^(6*T*m) [MOD 3*M]) (ho : orbit n v = 4) (r : ℕ) :
    ∃ z, z ≡ x*2^(2*T*q*m+r) [MOD M] ∧ orbit (n+(k+1+r)) z = 4 := by
  obtain ⟨z,hz,he⟩ := divide_step hs hM hx hq hv
  refine ⟨z*2^r, ?_, ?_⟩
  · rw [pow_add, ← Nat.mul_assoc x]
    exact he.mul_right _
  · rw [orbit_add, orbit_add k.succ r, halve, orbit_succ_first, hz, halve, ho]

end CollatzDeltaOne.HarvestTransfer.TwoStep
