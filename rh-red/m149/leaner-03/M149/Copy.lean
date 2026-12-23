import M149.Blocks
namespace M149
set_option autoImplicit false
set_option linter.unusedSimpArgs false

def src (u : Tape) (v d : Nat) :=
  R 49 (S true v (P false u)) (P true (P false (P true (S true d Z))))
def mid (u : Tape) (v g d : Nat) :=
  R 49 (S false g (P true (S true v (P false u)))) (P false (P false (P true (S true d Z))))
def dst (u : Tape) (v d : Nat) :=
  R 77 (S true d (P false (S true v (P true (P false u))))) (P true Z)

theorem copy_rest (u : Tape) (v g d : Nat) :
    mid u v g d ⟶* dst u (g+v+1) (d+v+1) := by
  induction v generalizing g d with
  | zero =>
    have t := m37 u g d
    simp only [mid, dst, Nat.add_zero, S, sp] at t ⊢
    exact t
  | succ v ih =>
    have a : mid u (v+1) g d ⟶* mid u v (g+1) (d+1) := by
      have t := m36 u v g d
      simp only [mid, S, sp] at t ⊢
      exact t
    rw [show g+(v+1)+1 = g+1+v+1 by omega, show d+(v+1)+1 = d+1+v+1 by omega]
    exact a.trans (ih _ _)

theorem copy (u : Tape) (v d : Nat) :
    src u v d ⟶* dst u v (d+v+1) := by
  cases v with
  | zero =>
    have t := m34 u d
    simp only [src, dst, S, sp, Nat.add_zero] at t ⊢
    exact t
  | succ v =>
    have a : src u (v+1) d ⟶* mid u v 0 (d+1) := by
      have t := m35 u v d
      simp only [src, mid, S, sp] at t ⊢
      exact t
    have b := copy_rest u v 0 (d+1)
    rw [Nat.zero_add, show d+1+v+1 = d+(v+1)+1 by omega] at b
    exact a.trans b

theorem copyQ (r x y a h n b p : Nat) :
    c49 r x y a h n b p ⟶* c77 r x y a h n b (p+b+1) := by
  unfold c49 c77
  exact copy _ _ _

theorem copyP (r x y a h n b p d : Nat) :
    c49d r x y a h n b p d ⟶* c77d r x y a h n b p (d+p+1) := by
  unfold c49d c77d
  exact copy _ _ _

def cmp (x g y n b : Nat) :=
  R 144 (S false g (P false (S true x (P true (P false (P true Z))))))
    (P true (S true y (P false (P true (P false (P true (P false (P true
      (S true n (P false (P true (S true b (P false (P true Z))))))))))))))

theorem cancel (x g y n b : Nat) :
    cmp (x+1) g (y+1) n b ⟶* cmp x (g+2) y n b := by
  have t := m51 x g y 0 0 n b 0
  simp only [cmp, S, sp] at t ⊢
  exact t

def next (n b : Nat) := c22 4 1 0 0 0 n b 0

theorem compare_ok (x g y n b : Nat) (lt : x < y) : cmp x g y n b ⟶* next n b := by
  induction x generalizing g y with
  | zero =>
    cases y with
    | zero => omega
    | succ y =>
      have t := m53 g y 0 0 n b 0
      simp only [cmp, next, c22, S, sp] at t ⊢
      exact t
  | succ x ih =>
    cases y with
    | zero => omega
    | succ y => exact (cancel x g y n b).trans (ih _ _ (by omega))

theorem compare_bad (x g y n b : Nat) (ge : y ≤ x) : Halts (cmp x g y n b) := by
  induction y generalizing g x with
  | zero =>
    have t := m52 x g 0 0 n b 0
    simp only [cmp, S, sp] at t ⊢
    exact t.back ⟨0,rfl⟩
  | succ y ih =>
    cases x with
    | zero => omega
    | succ x => exact (cancel x g y n b).back (ih _ _ (by omega))

theorem beginCmp (x y n b : Nat) :
    c135 0 x (y+1) 0 0 n b 0 ⟶* cmp x 0 (y+1) n b := k33 0 x y 0 0 n b 0
end M149
