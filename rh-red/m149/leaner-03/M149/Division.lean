import M149.Copy
import Mathlib.Data.Nat.Prime.Basic
namespace M149
set_option autoImplicit false
set_option linter.unusedSimpArgs false

-- v = P-k, g = k-1, a = s-1, d = m-s, f iff k > m.
def trial (u : Tape) (v g a d : Nat) (f : Bool) :=
  R 50 (S true a (S false g (P false (S true v (P true (P false u))))))
       (P true (P false (S true d (P false (P true (P f Z))))))
def initDiv (u : Tape) (p : Nat) := R 23 (P false u) (P true (S true p Z))
def exactDiv (u : Tape) (p : Nat) (prime : Bool) :=
  R (if prime then 68 else 69) (S true p (P true (P false u))) (P false (P prime Z))

theorem trial_inc (u : Tape) (v g a d : Nat) (f : Bool) :
    trial u (v+1) g a (d+1) f ⟶* trial u v (g+1) (a+1) d f := by
  cases f <;> cases a with
  | zero =>
    first
    | simpa only [trial,S,sp,pz] using m39 u v g d
    | simpa only [trial,S,sp,pz] using m43 u v g d
  | succ a =>
    first
    | simpa only [trial,S,sp,pz] using m40 u v g a d
    | simpa only [trial,S,sp,pz] using m44 u v g a d

theorem trial_wrap (u : Tape) (v g a : Nat) (f : Bool) :
    trial u (v+1) g (a+1) 0 f ⟶* trial u v (g+1) 0 (a+1) true := by
  cases f
  · simpa only [trial,S,sp,pz] using m41 u v g a
  · simpa only [trial,S,sp,pz] using m45 u v g a

theorem trial_exact (u : Tape) (g a : Nat) (f : Bool) :
    trial u 0 g (a+1) 0 f ⟶* exactDiv u g (!f) := by
  cases f
  · simpa only [trial,exactDiv,S,sp,pz,Bool.not_false,if_true] using m42 u g a
  · simpa [trial,exactDiv,S,sp,pz] using m46 u g a

theorem trial_grow (u : Tape) (g a d : Nat) :
    trial u 0 g a (d+1) true ⟶* trial u g 0 0 (a+d+2) false := by
  cases a with
  | zero => simpa only [trial,Nat.zero_add,S,sp,pz] using m47 u g d
  | succ a =>
    rw [show (a+1)+d+2 = (d+a)+3 by omega]
    simpa only [trial,S,sp,pz,ss true d a] using m48 u g a d

def divAt (u : Tape) (v g m : Nat) :=
  trial u v g (g%m) (m-1-g%m) (decide (m ≤ g))

theorem mod_step (m g : Nat) (hm : 2 ≤ m) :
    (g+1)%m = (g%m+1)%m := by
  rw [Nat.add_mod g 1 m, Nat.mod_eq_of_lt (show 1 < m by omega)]

theorem div_step (u : Tape) (v g m : Nat) (hm : 2 ≤ m) :
    divAt u (v+1) g m ⟶* divAt u v (g+1) m := by
  have hb := Nat.mod_lt g (show 0 < m by omega)
  unfold divAt
  rw [mod_step m g hm]
  by_cases h : g%m+1 = m
  · have a : g%m = m-2+1 := by omega
    have ha : m ≤ g+1 := by
      have := Nat.mod_le g m
      omega
    rw [h, Nat.mod_self, Nat.sub_zero, decide_eq_true ha,
        show m-1-g%m = 0 by omega, a, show m-1 = m-2+1 by omega]
    exact trial_wrap _ _ _ _ _
  · have hs : g%m+1 < m := by omega
    have flag : (m ≤ g+1) = (m ≤ g) := by
      apply propext
      constructor
      · intro le
        by_contra hn
        rw [Nat.mod_eq_of_lt (by omega : g < m)] at hs
        omega
      · omega
    rw [Nat.mod_eq_of_lt hs, show m-1-g%m = (m-1-(g%m+1))+1 by omega]
    have eq : decide (m ≤ g+1) = decide (m ≤ g) := by simp only [flag]
    rw [eq]
    exact trial_inc _ _ _ _ _ _

theorem sweep (u : Tape) (v g m : Nat) (hm : 2 ≤ m) :
    divAt u v g m ⟶* divAt u 0 (g+v) m := by
  induction v generalizing g with
  | zero => exact To.refl _
  | succ v ih =>
    rw [show g+(v+1) = g+1+v by omega]
    exact (div_step u v g m hm).trans (ih _)

theorem div_start (u : Tape) (p m : Nat) (hm : 2 ≤ m) :
    divAt u p 0 m = trial u p 0 0 (m-1) false := by
  simp [divAt, Nat.zero_mod, show ¬m ≤ 0 by omega]

theorem divides_iff (p m : Nat) (hm : 2 ≤ m) :
    m ∣ p+1 ↔ p%m+1 = m := by
  rw [Nat.dvd_iff_mod_eq_zero, mod_step m p hm]
  have hb := Nat.mod_lt p (show 0 < m by omega)
  by_cases e : p%m+1 = m
  · simp [e]
  · rw [Nat.mod_eq_of_lt (by omega : p%m+1 < m)]
    omega

theorem search_divisor (u : Tape) (p m : Nat) (hm : 2 ≤ m) (hp : m ≤ p+1)
    (prev : ∀ i, 2 ≤ i → i < m → ¬i ∣ p+1) :
    divAt u p 0 m ⟶* exactDiv u p (decide (Nat.Prime (p+1))) := by
  have s := sweep u p 0 m hm
  rw [Nat.zero_add] at s
  apply s.trans
  by_cases h : m ∣ p+1
  · have e := (divides_iff p m hm).mp h
    have test : decide (Nat.Prime (p+1)) = !decide (m ≤ p) := by
      by_cases lt : m ≤ p
      · have np : ¬Nat.Prime (p+1) := fun pr =>
          (Nat.prime_def_lt'.mp pr).2 m hm (by omega) h
        simp [np,lt]
      · have pr : Nat.Prime (p+1) :=
          Nat.prime_def_lt'.mpr ⟨by omega, fun i h1 h2 => prev i h1 (by omega)⟩
        simp [pr,lt]
    unfold divAt
    rw [test, show m-1-p%m = 0 by omega, show p%m = m-2+1 by omega]
    exact trial_exact _ _ _ _
  · have hb := Nat.mod_lt p (show 0 < m by omega)
    have ne := mt (divides_iff p m hm).mpr h
    have lt : m ≤ p := by
      by_contra hn
      exact h (by rw [show m = p+1 by omega])
    have rest := search_divisor u p (m+1) (by omega) (by omega) (by
      intro i lo hi
      by_cases e : i = m
      · exact e.symm ▸ h
      · exact prev i lo (by omega))
    rw [div_start u p (m+1) (by omega)] at rest
    apply To.trans _ rest
    unfold divAt
    rw [decide_eq_true lt, show m-1-p%m = m-2-p%m+1 by omega,
        show m+1-1 = p%m+(m-2-p%m)+2 by omega]
    exact trial_grow _ _ _ _
termination_by p+1-m
decreasing_by omega

theorem division (u : Tape) (p : Nat) (hp : 1 ≤ p) :
    initDiv u p ⟶* exactDiv u p (decide (Nat.Prime (p+1))) := by
  have s := search_divisor u p 2 (by decide) (by omega) (by intros; omega)
  rw [div_start u p 2 (by decide)] at s
  apply To.trans _ s
  simpa only [trial,initDiv,S,pz,sp] using m38 u p

theorem primeCase (r x y a h n b p : Nat) (hp : 1 ≤ p) (pr : Nat.Prime (p+1)) :
    c23 r x y a h n b p ⟶* c54 r x y a h n b p 0 := by
  apply To.trans _ (k49 r x y a h n b p)
  unfold c23 c68
  have t := fun u => division u p hp
  simp only [decide_eq_true pr] at t
  exact t _

theorem compositeCase (r x y a h n b p : Nat) (hp : 1 ≤ p) (pr : ¬Nat.Prime (p+1)) :
    c23 r x y a h n b p ⟶* c79 r x y a h n b p := by
  apply To.trans _ (k50 r x y a h n b p)
  unfold c23 c69
  rw [pz]
  have t := fun u => division u p hp
  simp only [decide_eq_false pr,exactDiv,if_false,Bool.false_eq_true,pz] at t
  exact t _
end M149
