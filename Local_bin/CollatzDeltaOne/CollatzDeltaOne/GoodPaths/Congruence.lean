import CollatzDeltaOne.GoodPaths.Core

/-!
Inverse words in the order read from the target outwards.
One congruence guarantees every division, including positivity,
and returns a start in the required ternary residue.
-/
namespace CollatzDeltaOne.GoodPaths.Schedule
open CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 1300000

def countO : List Bool → ℕ
  | [] => 0
  | false :: w => countO w
  | true :: w => countO w + 1

def offset : List Bool → ℕ
  | [] => 0
  | false :: w => offset w
  | true :: w => 2^w.length + 3 * offset w

def Matches (w : List Bool) (y a r : ℕ) : Prop :=
  (2^w.length * y) % (3^(countO w+r)) =
    (3^countO w * a + offset w) % (3^(countO w+r))

private theorem shift_eq {x y m : ℕ} (h : x % m = y % m) :
    x + m * (y / m) = y + m * (x / m) := by
  have hx := Nat.mod_add_div x m
  have hy := Nat.mod_add_div y m
  omega

private theorem eq_shift {x y m u v : ℕ} (h : x + m*u = y + m*v) : x % m = y % m := by
  have h' := congrArg (fun z => z % m) h
  simpa only [Nat.add_mul_mod_self_left] using h'

private theorem peel {k y b m : ℕ} (hy : 0 < y)
    (h : (2^(k+1)*y) % (3*m) = (2^k+3*b) % (3*m)) :
    ∃ z, 0 < z ∧ H z = y ∧ (2^k*z) % m = b % m := by
  obtain ⟨u,v,he⟩ : ∃ u v, 2^(k+1)*y + 3*m*u = 2^k+3*b+3*m*v :=
    ⟨_,_,shift_eq h⟩
  have he' : 2^k*(2*y-1) + 3*(m*u) = 3*b + 3*(m*v) := by
    have e : 2^(k+1)*y = 2^k*(2*y-1)+2^k := by
      calc
        _ = 2^k * (2*y) := by rw [pow_succ, Nat.mul_assoc]
        _ = 2^k * ((2*y-1)+1) := congrArg (fun n : ℕ => 2^k*n) (by omega : 2*y = (2*y-1)+1)
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    rw [e,Nat.mul_assoc 3 m u,Nat.mul_assoc 3 m v] at he
    omega
  have hd : 3 ∣ 2^k*(2*y-1) := by omega
  have hp : ¬ 3 ∣ 2^k := by
    intro ht
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ht)
  obtain ⟨z,hz⟩ := (Nat.prime_three.dvd_mul.mp hd).resolve_left hp
  refine ⟨z, by omega, ?_, ?_⟩
  · unfold H
    split <;> omega
  · apply eq_shift (u := u) (v := v)
    rw [hz,show 2^k*(3*z) = 3*(2^k*z) by ring] at he'
    omega

theorem start_of_matches (w : List Bool) {y a r : ℕ} (hy : 0 < y)
    (h : Matches w y a r) :
    ∃ n : ℕ, 0 < n ∧ orbit w.length n = y ∧ n % (3^r) = a % (3^r) := by
  induction w generalizing y with
  | nil =>
    exact ⟨y,hy,orbit_zero y,by simpa [Matches,countO,offset] using h⟩
  | cons c w ih =>
    cases c with
    | false =>
      have hw : Matches w (2*y) a r := by
        simpa only [Matches,List.length_cons,countO,offset,pow_succ (2:ℕ),
          Nat.mul_assoc] using h
      obtain ⟨n,hn,ho,hr⟩ := ih (y := 2*y) (by omega) hw
      refine ⟨n,hn,?_,hr⟩
      rw [List.length_cons,orbit_succ,ho]
      unfold H
      split <;> omega
    | true =>
      unfold Matches at h
      rw [List.length_cons,countO,offset,
        show countO w + 1 + r = countO w + r + 1 by omega,
        pow_succ' (3:ℕ) (countO w + r),pow_succ' (3:ℕ) (countO w),
        show 3*3^countO w*a+(2^w.length+3*offset w) =
          2^w.length+3*(3^countO w*a+offset w) by ring] at h
      obtain ⟨z,hz,he,hw⟩ := peel hy h
      obtain ⟨n,hn,ho,hr⟩ := ih (y := z) hz hw
      exact ⟨n,hn,by rw [List.length_cons,orbit_succ,ho,he],hr⟩

def WordCover (r d : ℕ) : Prop :=
  ∀ a : Fin (3^r), ∃ w : List Bool, w.length = d ∧ Matches w 4 a.val r

theorem reach (r d : ℕ) (h : WordCover r d) (a : Fin (3^r)) :
    ∃ y ∈ Inverse.layer d, y % 3^r = a.val := by
  obtain ⟨w,hd,hw⟩ := h a
  obtain ⟨y,_,he,hr⟩ := start_of_matches w (by decide : 0 < (4:ℕ)) hw
  rw [hd] at he
  exact ⟨y,(Inverse.mem_layer_iff d y).mpr he,hr.trans (Nat.mod_eq_of_lt a.isLt)⟩

#print axioms CollatzDeltaOne.GoodPaths.Schedule.reach

end CollatzDeltaOne.GoodPaths.Schedule
