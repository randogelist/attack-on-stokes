import CollatzFastShell.Spine.Cost
import CollatzFastShell.Spine.Paths
import CollatzFastShell.Spine.Clock
import CollatzFastShell.Spine.Mass

/-! BX42. A terminal mass pays for one start. The markers use distance
    from the first ordinary hit and distinguish EE from both odd arms. -/
namespace CollatzFastShell
noncomputable section
set_option autoImplicit false

structure Room (N x b : ℕ) : Prop where
  fits : 2^b*x < N
  full : N ≤ 2*(2^b*x)

theorem room_zero {N x : ℕ} (a : x < N) (b : N ≤ 2*x) : Room N x 0 :=
  ⟨by simpa using a, by simpa using b⟩

theorem room_step {N x b : ℕ} : Room N x (b+1) ↔ Room N (2*x) b := by
  have e : 2^(b+1)*x = 2^b*(2*x) := by rw [pow_succ, Nat.mul_assoc]
  constructor <;> intro a <;> exact ⟨by simpa only [e] using a.fits, by simpa only [e] using a.full⟩

theorem room_exists {N x : ℕ} (p : 0 < x) (q : x < N) : ∃ b, Room N x b := by
  suffices ∀ f y : ℕ, 0 < y → y < N → N ≤ y + f → ∃ b, Room N y b from
    this N x p q (by omega)
  intro f
  induction f with
  | zero => intro y _ h he; omega
  | succ f ih =>
    intro y hy hn h
    by_cases h2 : N ≤ 2*y
    · exact ⟨0, room_zero hn h2⟩
    obtain ⟨b,hb⟩ := ih (2*y) (by omega) (by omega) (by omega)
    exact ⟨b+1, room_step.mpr hb⟩

theorem Room.lt {N x b : ℕ} (a : Room N x b) : x < N := by
  have h : 0 < (2:ℕ)^b := by positivity
  have lo : x ≤ 2^b*x := by
    calc
      x = 1*x := (Nat.one_mul x).symm
      _ ≤ 2^b*x := Nat.mul_le_mul_right x (by omega)
  exact lo.trans_lt a.fits

theorem Room.anti {N x y b c : ℕ} (a : Room N x b)
    (u : Room N y c) (h : y ≤ x) : b ≤ c := by
  by_contra hn
  have hpow : (2:ℕ)^(c+1) ≤ 2^b :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have e := Nat.mul_le_mul hpow h
  rw [pow_succ, Nat.mul_comm (2^c) 2, Nat.mul_assoc] at e
  exact (not_lt_of_ge (u.full.trans e)) a.fits

theorem spare_eq {N x b : ℕ} (a : Room N x b) (f : ℕ) :
    spare N f x = min b f := by
  induction f generalizing x b with
  | zero => simp [spare]
  | succ f ih =>
    cases b with
    | zero =>
      have h : N ≤ 2*x := by simpa using a.full
      simp [spare, h]
    | succ b =>
      have u := room_step.mp a
      simp only [spare, if_neg (not_le_of_gt u.lt), ih u] <;> omega

def Batch (N : ℕ) (P : ℕ → Prop) (w : ℝ) (S : Finset ℕ) (c p : ℕ) : Prop :=
  w ≤ (S.card : ℝ) ∧ c+p ≤ 6*S.card ∧
    ∀ n ∈ S, N ≤ 2*n ∧ n < N ∧ Safe N n ∧ P n

theorem Batch.one {N n : ℕ} {P : ℕ → Prop} {w : ℝ} (hw : w ≤ 1)
    (lo : N ≤ 2*n) (hi : n < N) (ok : Safe N n) (p : P n) {k : ℕ} (hk : k ≤ 5) :
    Batch N P w {n} 1 k := by
  refine ⟨by simpa using hw, by rw [Finset.card_singleton]; omega, ?_⟩
  intro m hm
  obtain rfl := Finset.mem_singleton.mp hm
  exact ⟨lo, hi, ok, p⟩

theorem Batch.map {c p : ℕ} {S : Finset ℕ} {N : ℕ} {P Q : ℕ → Prop} {w v : ℝ}
    (a : Batch N P w S c p) (h : v ≤ w) (f : ∀ n, P n → Q n) : Batch N Q v S c p := by
  obtain ⟨hs,cost,g⟩ := a
  refine ⟨h.trans hs, cost, ?_⟩
  intro n hn
  obtain ⟨l,r,u,p⟩ := g n hn
  exact ⟨l,r,u,f n p⟩

theorem Batch.unary {c p q : ℕ} {S : Finset ℕ} {N : ℕ} {P : ℕ → Prop} {w : ℝ}
    (a : Batch N P w S c p) (h : 1+q ≤ p) : Batch N P w S (1+c) q := by
  obtain ⟨hs,cost,g⟩ := a
  exact ⟨hs, by omega, g⟩

theorem Batch.join {c u p q r : ℕ} {S U : Finset ℕ} {N : ℕ} {P Q R : ℕ → Prop} {w v z : ℝ}
    (a : Batch N P w S c p) (b : Batch N Q v U u q) (h : z ≤ w + v)
    (disj : ∀ n, P n → Q n → False)
    (left : ∀ n, P n → R n) (right : ∀ n, Q n → R n)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : r ≤ 5) : Batch N R z (S ∪ U) (1+c+u) r := by
  obtain ⟨hs,cs,f⟩ := a
  obtain ⟨hu,cu,g⟩ := b
  have hd : Disjoint S U := Finset.disjoint_left.mpr fun {n} hn hm =>
    disj n (f n hn).2.2.2 (g n hm).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, Nat.cast_add]
    exact h.trans (add_le_add hs hu)
  · rw [Finset.card_union_of_disjoint hd]
    omega
  · intro n hn
    rcases Finset.mem_union.mp hn with hS | hU
    · obtain ⟨l,r,u,p⟩ := f n hS
      exact ⟨l,r,u,left n p⟩
    · obtain ⟨l,r,u,p⟩ := g n hU
      exact ⟨l,r,u,right n p⟩

theorem Track.safe {N x t k : ℕ} (a : Track N x t k)
    (hx : 2 ≤ x) (hk : 14 ≤ k) : Safe N x := by
  refine ⟨by omega, t, a.hit, bx44 a.hit hx ?_ ?_ a.odd, a.bound⟩
  · have := a.total
    omega
  · intro i hi hp
    rcases hp with he|hu
    · subst i
      simp [odds]
    by_cases he : i = 0
    · subst i
      simp [odds]
    have := a.pref i (by omega) hi hu
    omega

/-- Padding does not change the marked ancestor. -/
theorem pad {N x b t k : ℕ} (a : Track N x t k) (hx : 2 ≤ x)
    (r : Room N x b) (hk : k ≤ 34) (bank : 14 ≤ k+2*b) :
    Safe N (2^b*x) ∧ Below (2^b*x) x t := by
  induction b generalizing x t k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact ⟨a.safe hx (by omega), Below.self a.hit⟩
  | succ b ih =>
    have u := room_step.mp r
    have e := a.E (u := min 34 (k+2)) (by omega) u.lt hk (by omega)
    obtain ⟨p,q⟩ := ih (x := 2*x) (t := t+1) (k := min 34 (k+2))
      e (by omega) u (by omega) (by omega)
    rw [pow_succ, Nat.mul_assoc]
    exact ⟨p, by simpa only [even_back] using q.up⟩

def EvenSide (x t n : ℕ) : Prop :=
  n = 2*x ∨ Below n (4*x) (t+2)

def OddSide (x t n : ℕ) : Prop :=
  ∃ y, 3*y+1 = 2*x ∧ Below n y (t+2)

theorem sides_disjoint {x t : ℕ} (a : Hit x t) (n : ℕ) (p : EvenSide x t n)
    (q : OddSide x t n) : False := by
  obtain ⟨y,e,b⟩ := q
  rcases p with he|hb
  · subst n
    obtain ⟨T, g, l, _⟩ := b
    have r := remaining_hit (i := 1) g (by omega)
    change Hit (C (2*x)) (T-1) at r
    rw [even_back] at r
    have eqTime := hit_unique r a
    omega
  · have eqVertex := hb.unique b
    omega

theorem odd_parent {x t n : ℕ} (p : OddSide x t n) : Below n x t := by
  obtain ⟨y,e,b⟩ := p
  have r := b.up.up
  rw [odd_back e, even_back] at r
  exact r

theorem even_parent {N x t k n : ℕ} (a : Track N x t k)
    (hx : 0 < x) (bn : 2*x < N) (hk : k ≤ 34)
    (p : EvenSide x t n) : Below n x t := by
  rcases p with he|b
  · subst n
    have r := (Below.self (a.E (u := k) hx bn hk (by omega)).hit).up
    rwa [even_back] at r
  · have r := b.up.up
    rw [show 4*x = 2*(2*x) by omega, even_back (2*x), even_back x] at r
    exact r

end
end CollatzFastShell
