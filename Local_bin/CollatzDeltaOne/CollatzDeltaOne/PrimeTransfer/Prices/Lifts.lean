import CollatzDeltaOne.Positive.Spine.Orbit

/-!
Short paths to 4, using one odd step. Put B = 3^b and T = B².
Modulo 3T² we can trade 6T doublings before taking the odd predecessor
for 2T(B+4) doublings after it. Choosing a seed modulo 3T costs O(T).
-/
namespace CollatzDeltaOne.Positive.Shortcut
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem cycle (s : ℕ) :
    ∃ c : ℕ, 4 ^ (3 ^ s) = 1 + 3 * 3^s * c := by
  induction s with
  | zero => exact ⟨1, by decide⟩
  | succ s ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c + 3*3^s*c^2 + 3*(3^s)^2*c^3, ?_⟩
    rw [pow_succ (3:ℕ) s, pow_mul, hc]
    ring

private theorem linear (a c n : ℕ) :
    (1+a*c)^n ≡ 1+a*c*n [MOD a*a] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul_right (1+a*c)).trans ?_
    rw [show (1+a*c*n)*(1+a*c) = 1+a*c*(n+1) + a*a*(c*c*n) by ring,
      Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl

private theorem seed {B T : ℕ} (hB : 0 < B) (hT : T = B*B)
    (s : ℕ) (hs : T = 3^s) :
    ∃ x k : ℕ, k < 4*T ∧ 3*x+1 = 8*2^k ∧ x*(B+4) ≡ 3*x+1 [MOD T] := by
  let w := 1 + (B-1)*B
  have hw : w*(B+1) = 1+T*B := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    unfold w
    rw [hT,ha,Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  obtain ⟨i,hi,h⟩ := reach_bounded (y := 3*w+1) (by omega) (s+1)
  rw [Nat.add_sub_cancel, ← hs] at hi
  rw [pow_succ, ← hs, Nat.mul_comm T 3] at h
  obtain ⟨c,hc⟩ := cycle s
  rw [← hs] at hc
  have hu : 2^(2*T) ≡ 1 [MOD 3*T] := by
    rw [pow_mul, show (2:ℕ)^2 = 4 by decide, hc, Nat.add_modulus_mul_modEq_iff] <;>
      exact Nat.ModEq.rfl
  let k := i+2*T-1
  have hk : k+1 = i+2*T := by unfold k; omega
  have he : 8*2^k ≡ 3*w+1 [MOD 3*T] := by
    rw [show 8*2^k = 4*2^(k+1) by rw [pow_succ]; ring, hk, pow_add, ← Nat.mul_assoc]
    exact (hu.mul_left _).trans (by rw [Nat.mul_one]; exact h)
  have hm := he.of_dvd (dvd_mul_right 3 T)
  change 8*2^k % 3 = (3*w+1) % 3 at hm
  obtain ⟨x,hx⟩ : ∃ x : ℕ, 3*x+1 = 8*2^k := ⟨(8*2^k)/3, by omega⟩
  rw [← hx] at he
  have hxw : x ≡ w [MOD T] :=
    Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0) (Nat.ModEq.add_right_cancel' 1 he)
  refine ⟨x,k,by omega,hx,?_⟩
  have hz : x*(B+1) ≡ 1 [MOD T] := by
    refine (hxw.mul_right _).trans ?_
    rw [hw, Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl
  rw [show x*(B+4) = 3*x+x*(B+1) by ring]
  exact hz.add_left _

/-- Transfer a whole block of doublings through an odd inverse step.
The extra factor of 3 in the modulus pays for the division by 3. -/
theorem phase {T x q c : ℕ} (hc : 4^T = 1+3*T*c)
    (hq : x*q ≡ 3*x+1 [MOD T]) (m : ℕ) :
    (3*x+1)*2^(6*T*m) ≡ 3*(x*2^(2*T*q*m))+1 [MOD 3*(3*T*T)] := by
  let a := 3*T
  have hh : (3*x+1)*2^(6*T*m) ≡ 3*(x*2^(2*T*q*m))+1 [MOD a*a] := by
    have hu : 2^(2*T) = 1+a*c := by
      rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
      exact hc
    rw [show 6*T*m = 2*T*(3*m) by ring, show 2*T*q*m = 2*T*(q*m) by ring,
      pow_mul (2:ℕ) (2*T), pow_mul (2:ℕ) (2*T), hu]
    refine ((linear a c (3*m)).mul_left (3*x+1)).trans ?_
    refine Nat.ModEq.trans ?_
      ((((linear a c (q*m)).mul_left x).mul_left 3).add_right 1).symm
    have h := ((hq.symm.mul_right (c*m)).mul_left' (3*a)).add_left (3*x+1)
    rw [show 3*a*T = a*a by unfold a; ring] at h
    convert h using 1 <;> ring
  rw [show a*a = 3*(3*T*T) by unfold a; ring] at hh
  exact hh

private theorem translate {T x q k c : ℕ} (hc : 4^T = 1+3*T*c)
    (hx : 3*x+1 = 8*2^k) (hq : x*q ≡ 3*x+1 [MOD T]) (m : ℕ) :
    ∃ z : ℕ, 3*z+1 = 8*2^(k+6*T*m) ∧ z ≡ x*2^(2*T*q*m) [MOD 3*T*T] := by
  have hh := phase hc hq m
  rw [hx, Nat.mul_assoc 8, ← pow_add] at hh
  have hm := hh.of_dvd (dvd_mul_right 3 (3*T*T))
  change 8*2^(k+6*T*m) % 3 = (3*(x*2^(2*T*q*m))+1) % 3 at hm
  obtain ⟨z,hz⟩ : ∃ z : ℕ, 3*z+1 = 8*2^(k+6*T*m) :=
    ⟨(8*2^(k+6*T*m))/3, by omega⟩
  rw [← hz] at hh
  exact ⟨z,hz,Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0)
    (Nat.ModEq.add_right_cancel' 1 hh)⟩

theorem turn {x y T s : ℕ} (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0)
    (hs : T = 3^s) :
    ∃ j : ℕ, j < 4*T ∧ x*2^j ≡ y [MOD 3*T] := by
  obtain ⟨u,hu,hu'⟩ := reach_bounded hx (s+1)
  obtain ⟨v,hv,hv'⟩ := reach_bounded hy (s+1)
  rw [Nat.add_sub_cancel, ← hs] at hu hv
  rw [pow_succ, ← hs, Nat.mul_comm T 3] at hu' hv'
  obtain ⟨c,hc⟩ := cycle s
  rw [← hs] at hc
  have hp : 2^(2*T) ≡ 1 [MOD 3*T] := by
    rw [pow_mul, show (2:ℕ)^2 = 4 by decide, hc, Nat.add_modulus_mul_modEq_iff] <;>
      exact Nat.ModEq.rfl
  let j := v+2*T-u
  have hej : u+j = v+2*T := by unfold j; omega
  refine ⟨j,by omega, (hu'.symm.mul_right _).trans ?_⟩
  rw [Nat.mul_assoc 4 (2^u) (2^j), ← pow_add, hej, pow_add, ← Nat.mul_assoc 4 (2^v)]
  exact (hp.mul_left _).trans (by rw [Nat.mul_one]; exact hv')

theorem from_unit {x y T s : ℕ} (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0)
    (hs : T = 3^s) :
    ∃ j : ℕ, j < 4*T*T ∧ x*2^j ≡ y [MOD 3*T*T] := by
  rw [Nat.mul_assoc 4 T T, Nat.mul_assoc 3 T T]
  exact turn hx hy (s := s+s) (by rw [pow_add, ← hs])

theorem halve (x n : ℕ) : orbit n (x*2^n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbit_succ_first, pow_succ, ← Nat.mul_assoc]
    have h : H (x*2^n*2) = x*2^n := by rw [H]; split <;> omega
    rw [h, ih]

private theorem arrival {k z : ℕ} (hz : 3*z+1 = 8*2^k) (r : ℕ) :
    orbit (k+1+r) (z*2^r) = 4 := by
  have h : H z = 4*2^k := by rw [H]; split <;> omega
  rw [orbit_add, halve, orbit_succ_first, h, halve]

private theorem split_cost {B T j k : ℕ} (hB : 0 < B) (hT : T = B*B)
    (hj : j < 4*T*T) (hk : k < 4*T) :
    ∃ m r : ℕ, j = 2*T*(B+4)*m+r ∧ k+6*T*m+1+r < 54*T*B := by
  let d := 2*T*(B+4)
  have ht : 0 < T := by rw [hT]; positivity
  have hd : 0 < d := by unfold d; positivity
  let m := j / d
  let r := j % d
  have hr : r < d := Nat.mod_lt _ hd
  have hm : m < 2*B := by
    refine (Nat.div_lt_iff_lt_mul hd).mpr (hj.trans_le ?_)
    unfold d
    calc
      4*T*T = 2*B*(2*T*B) := by rw [hT]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have h₁ := Nat.mul_le_mul_left (6*T) hm.le
  have h₂ : T ≤ T*B := by simpa using Nat.mul_le_mul_left T hB
  refine ⟨m,r, (Nat.div_add_mod j d).symm, ?_⟩
  rw [show 6*T*(2*B) = 12*(T*B) by ring] at h₁
  rw [show d = 2*(T*B) + 8*T by unfold d; ring] at hr
  rw [show 54*T*B = 54*(T*B) by ring]
  omega

/-- All units at precision 4b+1 occur on actual trajectories to 4
of length less than 54 times 3^(3b). -/
theorem short_reach {b y : ℕ} (hb : 0 < b) (hy : y % 3 ≠ 0) :
    ∃ z k : ℕ, k < 2*3^(3*b+3) ∧ z ≡ y [MOD 3^(4*b+1)] ∧ orbit k z = 4 := by
  let B := 3^b
  let T := B*B
  have hB : 0 < B := by unfold B; positivity
  have hs : T = 3^(b+b) := (pow_add (3:ℕ) b b).symm
  obtain ⟨x,k,hk,hx,hq⟩ := seed hB (show T = B*B from rfl) _ hs
  have hx3 : x % 3 ≠ 0 := by
    have hd : 3 ∣ T := by rw [hs]; exact dvd_pow_self 3 (by omega : b+b ≠ 0)
    have h := hq.of_dvd hd
    change x*(B+4) % 3 = (3*x+1) % 3 at h
    intro he
    rw [Nat.mul_mod, he, Nat.zero_mul] at h
    omega
  obtain ⟨j,hj,hjy⟩ := from_unit hx3 hy hs
  obtain ⟨m,r,hjr,hcost⟩ := split_cost hB (show T = B*B from rfl) hj hk
  obtain ⟨c,hc⟩ := cycle (b+b)
  rw [← hs] at hc
  obtain ⟨z,hz,hzy⟩ := translate hc hx hq m
  refine ⟨z*2^r, k+6*T*m+1+r, ?_, ?_, arrival hz r⟩
  · rw [show 2*3^(3*b+3) = 54*T*B by
        rw [show 3*b+3 = (b+b)+b+3 by omega, pow_add, pow_add, ← hs]
        unfold B
        ring]
    exact hcost
  · rw [show 3^(4*b+1) = 3*T*T by
        rw [show 4*b+1 = (b+b)+(b+b)+1 by omega, pow_succ, pow_add, ← hs]
        ring]
    rw [hjr, pow_add, ← Nat.mul_assoc x] at hjy
    exact (hzy.mul_right _).trans hjy

#print axioms short_reach
end CollatzDeltaOne.Positive.Shortcut
