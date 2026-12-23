import M149.Division
namespace M149
set_option autoImplicit false

theorem prep (r x y h n b p : Nat) :
    c0 r x y 0 h n b p ⟶* c40 r x y 0 (h+n) 0 b (p+n) := by
  induction n generalizing h p with
  | zero => exact k3 _ _ _ _ _ _ _
  | succ n ih =>
    rw [show h+(n+1)=h+1+n by omega, show p+(n+1)=p+1+n by omega]
    exact (k4 _ _ _ _ _ _ _ _).trans ((k5 _ _ _ _ _ _ _ _).trans (ih _ _))

theorem doubleN (r x y h n b p : Nat) :
    c7 r x y 0 h n b p ⟶* c8 r x y 0 0 (n+h) b (p+h) := by
  induction h generalizing n p with
  | zero => exact k9 _ _ _ _ _ _ _
  | succ h ih =>
    rw [show n+(h+1)=n+1+h by omega, show p+(h+1)=p+1+h by omega]
    exact (k10 _ _ _ _ _ _ _ _).trans ((k11 _ _ _ _ _ _ _ _).trans (ih _ _))

theorem restore (r x y a h n b p : Nat) :
    c13 r x y a h n b p ⟶* c8 r x y a 0 (n+h) b p := by
  induction h generalizing n with
  | zero => exact k17 _ _ _ _ _ _ _
  | succ h ih =>
    rw [show n+(h+1)=n+1+h by omega]
    exact (k18 _ _ _ _ _ _ _ _).trans (ih _)

theorem addN (r x y a h n b p : Nat) :
    c16 r x y a h n b p ⟶* c13 r x y (a+n) (h+n) 0 b p := by
  induction n generalizing a h with
  | zero => exact k14 _ _ _ _ _ _ _
  | succ n ih =>
    rw [show a+(n+1)=a+1+n by omega, show h+(n+1)=h+1+n by omega]
    exact (k15 _ _ _ _ _ _ _ _).trans ((k16 _ _ _ _ _ _ _ _).trans (ih _ _))

theorem mkBound (r x y a n b p : Nat) :
    c8 r x y a 0 n b p ⟶* c79 r x y (a+n*p) 0 n b 0 := by
  induction p generalizing a with
  | zero => exact k12 _ _ _ _ _ _ _
  | succ p ih =>
    apply (k13 _ _ _ _ _ _ _ _).trans
    apply (addN _ _ _ _ _ _ _ _).trans
    apply (restore _ _ _ _ _ _ _ _).trans
    rw [Nat.zero_add, Nat.zero_add, Nat.mul_succ, show a+(n*p+n)=a+n+n*p by omega]
    exact ih _

theorem prod (r x y a h n b p d : Nat) :
    c4 r x y a h n b p d ⟶* c54 r (x+d) y a h n b p 0 := by
  induction d generalizing x with
  | zero => exact k28 _ _ _ _ _ _ _ _
  | succ d ih =>
    rw [show x+(d+1)=x+1+d by omega]
    exact (k29 _ _ _ _ _ _ _ _ _).trans ((k30 _ _ _ _ _ _ _ _ _).trans (ih _))

theorem multiply (r x y a h n b p d : Nat) :
    c42 r x y a h (n+1) (b+1) p d ⟶* c54 r (d+x*(p+1)) y a h (n+1) (b+1) p 0 := by
  induction x generalizing d with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    apply (k26 _ _ _ _ _ _ _ _).trans
    simpa only [Nat.zero_add, Nat.add_zero] using prod r 0 y a h (n+1) (b+1) p d
  | succ x ih =>
    apply (k27 _ _ _ _ _ _ _ _ _).trans
    apply (copyP _ _ _ _ _ _ _ _ _).trans
    apply (k23 _ _ _ _ _ _ _ _ _).trans
    rw [Nat.succ_mul, show d+(x*(p+1)+(p+1)) = d+p+1+x*(p+1) by omega]
    exact ih _

theorem power (r x y a h n b p : Nat) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    c54 r x y a h n b p 0 ⟶* c79 r (x*(p+1)^a) y (h+a) 0 n b p := by
  obtain ⟨n,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ t, b=t+1 := ⟨b-1,by omega⟩
  induction a generalizing x h with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one]
    exact k25 _ _ _ _ _ _ _
  | succ a ih =>
    apply (k24 _ _ _ _ _ _ _ _).trans
    apply (multiply _ _ _ _ _ _ _ _ _).trans
    rw [Nat.zero_add, Nat.pow_succ, Nat.mul_comm ((p+1)^a), ← Nat.mul_assoc,
        show h+(a+1)=h+1+a by omega]
    exact ih _ _

theorem examine (r x y a n b p : Nat) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    c79 r x y (a+1) 0 n b p ⟶*
      c79 r (x * (if Nat.Prime (p+b+1+1) then (p+b+1+1)^a else 1)) y a 0 n b (p+b+1) := by
  apply (k20 _ _ _ _ _ _ _ _).trans
  apply (copyQ _ _ _ _ _ _ _ _).trans
  have t : c77 r x y a 0 n b (p+b+1) ⟶* c23 r x y a 0 n b (p+b+1) := by
    obtain ⟨n,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
    exact k22 _ _ _ _ _ _ _
  apply t.trans
  split
  next hp =>
    apply (primeCase _ _ _ _ _ _ _ _ (by omega) hp).trans
    simpa only [Nat.zero_add] using power r x y a 0 n b (p+b+1) hn hb
  next hp =>
    rw [Nat.mul_one]
    exact compositeCase _ _ _ _ _ _ _ _ (by omega) hp

end M149
