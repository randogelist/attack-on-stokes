import RHRed.GIGAGP.M149Proof.TrialTail

/-! Trial division in the physical machine. The divisor marker is advanced
once per candidate unit. The second flag records whether a wrap has occurred,
so on the first exact division it distinguishes equality from a proper divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace GPArithmetic.M149.Machine.Symbolic

namespace Trial

/- Left tape beyond the separator preceding the candidate. -/
variable (B : ℕ → List Bool)

def flagTail (w : Bool) (z : ℕ) : List Bool :=
  if w then true :: bits false z [] else bits false z []

/-- At back, the remaining candidate has length u+1, the gap has length
k+1 and the divisor is represented by s+1 ones and t ones around a zero. -/
def mark (u k s t : ℕ) (w : Bool) : Stage :=
  fun l z => L 50 (bits true (s+1) (bits false (k+1) (bits true (u+1) (false :: B l))))
    (false :: bits true t (false :: true :: flagTail w z))

theorem reset (t : ℕ) (l r : List Bool) :
    Moves (L 83 (false :: bits true (t+2) (false :: l)) r)
      (L 50 (true :: false :: l) (false :: bits true t (false :: r))) := by
  refine (LL edge83_0 _ _).trans ?_
  refine (crossL edge84_1 (t+2) _ _).trans ?_
  refine (LR edge84_0 _ _).trans ?_
  refine (RR edge51_1 _ _).trans ?_
  exact RL edge85_1 _ _

theorem initial (p : ℕ) :
    Route (fun l z => R 23 (false :: B l) (bits true (p+1) (bits false z [])))
      (mark B p 0 0 1 false) := by
  apply by_moves
  intro l z
  refine ⟨l, z-1-1-1-1-1-1, ?_⟩
  refine (crossR edge23_1 (p+1) _ _).trans ?_
  refine (RRblank edge23_0 _ _).trans ?_
  refine (RRblank edge22_0 _ _).trans ?_
  refine (RRblank edge79_0 _ _).trans ?_
  refine (RRblank edge80_0 _ _).trans ?_
  refine (RRblank edge81_0 _ _).trans ?_
  refine (RLblank edge82_0 _ _).trans ?_
  exact reset 1 _ _

theorem pop (u k s t l z : ℕ) (w : Bool) :
    Moves (mark B u k s t w l z)
      (L 86 (bits true u (false :: B l)) (bits false (k+2)
        (bits true (s+1) (false :: bits true t (false :: true :: flagTail w z))))) := by
  refine (crossL edge50_1 (s+1) _ _).trans ?_
  refine (LL edge50_0 _ _).trans ?_
  refine (crossL edge49_0 k _ _).trans ?_
  refine (LL edge49_1 _ _).trans ?_
  simp only [bits_succ, bits_flip]
  exact Moves.refl _

theorem widen (u k s t l z : ℕ) (w : Bool) :
    Moves (mark B (u+1) k s t w l z)
      (R 85 (bits true (s+2) (bits false (k+2) (bits true (u+1) (false :: B l))))
        (bits true t (false :: true :: flagTail w z))) := by
  refine (pop B (u+1) k s t l z w).trans ?_
  refine (LR edge86_1 _ _).trans ?_
  refine (crossR edge87_0 (k+2) _ _).trans ?_
  refine (RR edge87_1 _ _).trans ?_
  refine (crossR edge88_1 s _ _).trans ?_
  refine (RR edge88_0 _ _).trans ?_
  simp only [bits_succ, bits_flip]
  exact Moves.refl _

theorem shortStep (u k s t : ℕ) (w : Bool) :
    Route (mark B (u+1) k s (t+1) w) (mark B u (k+1) (s+1) t w) := by
  apply by_moves
  intro l z
  refine ⟨l, z, (widen B u k s (t+1) l z w).trans ?_⟩
  exact RL edge85_1 _ _

theorem setFlag (w : Bool) (z : ℕ) (l : List Bool) :
    ∃ z', Moves (R 20 (true :: l) (flagTail w z))
      (L 83 l (true :: flagTail true z')) := by
  cases w with
  | false =>
    refine ⟨z-1, (RLblank edge20_0 _ _).trans ?_⟩
    exact LL edge21_1 _ _
  | true =>
    refine ⟨z, (RL edge20_1 _ _).trans ?_⟩
    exact LL edge21_1 _ _

theorem wrapStep (u k s : ℕ) (w : Bool) :
    Route (mark B (u+1) k s 0 w) (mark B u (k+1) 0 s true) := by
  apply by_moves
  intro l z
  obtain ⟨z', hz⟩ := setFlag w z (false :: bits true (s+2)
    (bits false (k+2) (bits true (u+1) (false :: B l))))
  refine ⟨l, z', (widen B u k s 0 l z w).trans ?_⟩
  refine (RR edge85_0 _ _).trans ?_
  refine (RR edge89_1 _ _).trans ?_
  refine hz.trans ?_
  exact reset s _ _

theorem restore (p s t l z : ℕ) (w : Bool) :
    Moves (mark B 0 p s t w l z)
      (R 92 (bits true (s+2) (false :: bits true (p+1) (false :: B l)))
        (bits true t (false :: true :: flagTail w z))) := by
  refine (pop B 0 p s t l z w).trans ?_
  refine (LR edge86_0 _ _).trans ?_
  refine (crossR edge90_0 (p+2) _ _).trans ?_
  refine (RL edge90_1 _ _).trans ?_
  refine (LR edge55_1 _ _).trans ?_
  refine (crossR edge91_1 (s+1) _ _).trans ?_
  exact RR edge91_0 _ _

theorem grow (p s t : ℕ) :
    Route (mark B 0 p s (t+1) true) (mark B p 0 0 (s+t+2) false) := by
  apply by_moves
  intro l z
  refine ⟨l, z, (restore B p s (t+1) l z true).trans ?_⟩
  refine (RR edge92_1 _ _).trans ?_
  refine (crossR edge80_1 t _ _).trans ?_
  refine (RR edge80_0 _ _).trans ?_
  refine (RR edge81_1 _ _).trans ?_
  refine (RL edge82_1 _ _).trans ?_
  simp only [bits_succ, bits_flip, bits_join]
  exact reset (s+t+2) _ _

theorem exactDivision (p s l z : ℕ) (w : Bool) :
    Moves (mark B 0 p s 0 w l z)
      (R 94 (bits true (s+4) (false :: bits true (p+1) (false :: B l)))
        (flagTail w z)) := by
  refine (restore B p s 0 l z w).trans ?_
  refine (RR edge92_0 _ _).trans ?_
  exact RR edge93_1 _ _

def primeExit (p : ℕ) : Stage :=
  fun l z => L 68 (false :: bits true (p+1) (false :: B l)) (true :: bits false z [])

def compositeExit (p : ℕ) : Stage :=
  fun l z => L 104 (bits true (p+1) (false :: B l)) (bits false z [])

theorem finishPrime (p s : ℕ) : Route (mark B 0 p s 0 false) (primeExit B p) := by
  apply by_moves
  intro l z
  refine ⟨l, z-1+1+(s+3), (exactDivision B p s l z false).trans ?_⟩
  refine (RLblank edge94_0 _ _).trans ?_
  refine (crossL edge95_1 (s+4) _ _).trans ?_
  refine (LR edge95_0 _ _).trans ?_
  refine (RL edge96_0 _ _).trans ?_
  unfold primeExit
  rw [← bits_join false (s+3) (z-1+1)]
  exact Moves.refl _

theorem finishComposite (p s : ℕ) :
    Route (mark B 0 p s 0 true) (compositeExit B p) := by
  apply by_moves
  intro l z
  refine ⟨l, z+1+(s+4)+1, (exactDivision B p s l z true).trans ?_⟩
  refine (RL edge94_1 _ _).trans ?_
  refine (crossL edge69_1 (s+4) _ _).trans ?_
  refine (LL edge69_0 _ _).trans ?_
  unfold compositeExit
  rw [bits_succ false (z+1+(s+4)), ← bits_join false (s+4) (z+1)]
  exact Moves.refl _

/-- After k advances, the head is at residue k modulo m, and the second
flag records whether k is at least m. -/
def point (u k m : ℕ) : Stage :=
  mark B u k (k % m) (m-1-k%m) (decide (m ≤ k))

theorem stepPoint (u k m : ℕ) (hm : 2 ≤ m) :
    Route (point B (u+1) k m) (point B u (k+1) m) := by
  have hk := Nat.mod_lt k (show 0 < m by omega)
  have he : (k+1) % m = (k%m+1) % m := by
    rw [Nat.add_mod k 1 m, Nat.mod_eq_of_lt (show 1 < m by omega)]
  unfold point
  by_cases h : k%m+1 = m
  · have hl := Nat.mod_le k m
    have hw : decide (m ≤ k+1) = true := decide_eq_true (by omega)
    rw [he, h, Nat.mod_self, hw, show m-1-k%m = 0 by omega, Nat.sub_zero,
      show m-1 = k%m by omega]
    exact wrapStep B u k (k%m) _
  · have hs : k%m+1 < m := by omega
    have hw : decide (m ≤ k+1) = decide (m ≤ k) := by
      by_cases hw : m ≤ k
      · rw [decide_eq_true hw, decide_eq_true (show m ≤ k+1 by omega)]
      · have hk' := Nat.mod_eq_of_lt (show k < m by omega)
        rw [decide_eq_false hw, decide_eq_false (show ¬m ≤ k+1 by omega)]
    rw [he, Nat.mod_eq_of_lt hs, hw, show m-1-k%m = m-1-(k%m+1)+1 by omega]
    exact shortStep B u k (k%m) _ _

theorem advance (u k m : ℕ) (hm : 2 ≤ m) :
    Route (point B u k m) (point B 0 (k+u) m) := by
  induction u generalizing k with
  | zero => exact Route.refl _
  | succ u ih =>
    rw [show k+(u+1) = k+1+u by omega]
    exact (stepPoint B u k m hm).trans (ih (k+1))

theorem divide (p m : ℕ) (hm : 2 ≤ m) :
    Route (mark B p 0 0 (m-1) false) (point B 0 p m) := by
  have h := advance B p 0 m hm
  rw [Nat.zero_add] at h
  have hi : point B p 0 m = mark B p 0 0 (m-1) false := by
    unfold point
    rw [Nat.zero_mod, Nat.sub_zero, decide_eq_false (show ¬ m ≤ 0 by omega)]
  rw [hi] at h
  exact h

theorem exact_iff (p m : ℕ) (hm : 2 ≤ m) :
    m ∣ p+1 ↔ p%m+1 = m := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod p 1 m, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hr := Nat.mod_lt p (show 0 < m by omega)
  by_cases h : p%m+1 = m
  · rw [h, Nat.mod_self]
    simp
  · rw [Nat.mod_eq_of_lt (show p%m+1 < m by omega)]
    omega

theorem nextDivisor (p m : ℕ) (hm : 2 ≤ m) (hlt : m < (p+1).minFac) :
    Route (mark B p 0 0 (m-1) false) (mark B p 0 0 m false) := by
  have hle := Nat.minFac_le (show 0 < p+1 by omega)
  have hd : ¬ m ∣ p+1 := fun hd => (Nat.not_le.mpr hlt) (Nat.minFac_le_of_dvd hm hd)
  have hs := mt (exact_iff p m hm).mpr hd
  have hr := Nat.mod_lt p (show 0 < m by omega)
  refine (divide B p m hm).trans ?_
  unfold point
  rw [decide_eq_true (show m ≤ p by omega), show m-1-p%m = (m-2-p%m)+1 by omega]
  have hg := grow B p (p%m) (m-2-p%m)
  rw [show p%m+(m-2-p%m)+2 = m by omega] at hg
  exact hg

/-- All proposals before the least divisor have nonzero remainder. -/
theorem firstDivisor (p d : ℕ) (hd : d+2 ≤ (p+1).minFac) :
    Route (mark B p 0 0 1 false) (mark B p 0 0 (d+1) false) := by
  induction d with
  | zero => exact Route.refl _
  | succ d ih =>
    refine (ih (by omega)).trans ?_
    exact nextDivisor B p (d+2) (by omega) (by omega)

theorem decideTrial (p : ℕ) (hp : 2 ≤ p) :
    Route (fun l z => R 23 (false :: B l) (bits true (p+1) (bits false z [])))
      (mark B 0 p (p % (p+1).minFac) 0 (decide ((p+1).minFac ≤ p))) := by
  have hm := (Nat.minFac_prime (show p+1 ≠ 1 by omega)).two_le
  have h := firstDivisor B p ((p+1).minFac-2) (by omega)
  rw [show (p+1).minFac-2+1 = (p+1).minFac-1 by omega] at h
  refine (initial B p).trans (h.trans ?_)
  have ha := divide B p (p+1).minFac hm
  have hs := (exact_iff p (p+1).minFac hm).mp (Nat.minFac_dvd _)
  unfold point at ha
  rw [show (p+1).minFac-1-p%(p+1).minFac = 0 by omega] at ha
  exact ha

end Trial

theorem testPrime (q r x y a n p : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (hp : 2 ≤ p)
    (h : Nat.Prime (p+1)) :
    Route (primeTest q r x y a n p) (powering q r x y a 0 n p) := by
  let B := fun l => bits true q (side [n+1, 1, a+1, y+1, x+1, r+1] l)
  have hd := Trial.decideTrial B p hp
  have he : ¬ (p+1).minFac ≤ p := by rw [h.minFac_eq]; omega
  rw [decide_eq_false he] at hd
  exact hd.trans ((Trial.finishPrime B p _).trans (trialPrimeTail q r x y a n p hq hn hp))

theorem testComposite (q r x y a n p : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (hp : 2 ≤ p)
    (h : ¬ Nat.Prime (p+1)) :
    Route (primeTest q r x y a n p) (candidate q r x y a n p) := by
  let B := fun l => bits true q (side [n+1, 1, a+1, y+1, x+1, r+1] l)
  have hd := Trial.decideTrial B p hp
  have he : (p+1).minFac ≤ p :=
    Nat.le_of_lt_succ ((Nat.not_prime_iff_minFac_lt (by omega)).mp h)
  rw [decide_eq_true he] at hd
  exact hd.trans ((Trial.finishComposite B p _).trans
    (trialCompositeTail q r x y a n p hq hn hp))

#print axioms testPrime
#print axioms testComposite

end GPArithmetic.M149.Machine.Symbolic
