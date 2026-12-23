import RHRed.GIGAGP.M149Proof.Straight

/-! The shared copying routine at state 49 and the probes that follow it.
The number of unprocessed source units decreases at every crossing.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace GPArithmetic.M149.Machine.Symbolic

theorem turnZeroL (t : State) (n : ℕ) (l r : List Bool) :
    Moves (L t (bits false n (false :: l)) r) (L t (false :: bits false n l) r) := by
  rw [bits_flip]
  exact Moves.refl _

/-- u+1 unprocessed bits, a gap of k+1 blanks and d+1 destination bits. -/
def copyPoint (u k d z : ℕ) (l : List Bool) : Config :=
  atState 49 (bits true u (false :: l))
    (true :: bits false (k+1) (bits true (d+1) (bits false z [])))

def copyDone (u d z : ℕ) (l : List Bool) : Config :=
  atState 77 (bits true d (false :: bits true (u+1) (false :: l))) (true :: bits false z [])

theorem copy_more (u k d z : ℕ) (l : List Bool) :
    ∃ z', Moves (copyPoint (u+1) k d z l) (copyPoint u (k+1) (d+1) z' l) := by
  refine ⟨z - 1 - 1 - 1 + 1 + 1, ?_⟩
  refine (RL edge49_1 _ _).trans ?_
  refine (LR edge86_1 _ _).trans ?_
  refine (RR edge87_0 _ _).trans ?_
  refine (RR edge87_0 _ _).trans ?_
  refine (crossR edge87_0 k _ _).trans ?_
  refine (RR edge87_1 _ _).trans ?_
  refine (crossR edge88_1 d _ _).trans ?_
  refine (RRblank edge88_0 _ _).trans ?_
  refine (RRblank edge85_0 _ _).trans ?_
  refine (RLblank edge89_0 _ _).trans ?_
  refine (LL edge48_0 _ _).trans ?_
  refine (LL edge50_1 _ _).trans ?_
  refine (crossL edge50_1 d _ _).trans ?_
  refine (LL edge50_1 _ _).trans ?_
  refine (turnZeroL 50 k _ _).trans ?_
  refine (LL edge50_0 _ _).trans ?_
  refine (crossL edge49_0 k _ _).trans ?_
  refine (LL edge49_0 _ _).trans ?_
  simp only [copyPoint, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more,
    bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem copy_last (k d z : ℕ) (l : List Bool) :
    ∃ z', Moves (copyPoint 0 k d z l) (copyDone k (d+1) z' l) := by
  refine ⟨z - 1 - 1 - 1 + 1 + 1, ?_⟩
  refine (RL edge49_1 _ _).trans ?_
  refine (LR edge86_0 _ _).trans ?_
  refine (RR edge90_0 _ _).trans ?_
  refine (RR edge90_0 _ _).trans ?_
  refine (crossR edge90_0 k _ _).trans ?_
  refine (RL edge90_1 _ _).trans ?_
  refine (turnL 55 k _ _).trans ?_
  refine (LR edge55_1 _ _).trans ?_
  refine (RR edge91_1 _ _).trans ?_
  refine (crossR edge91_1 d _ _).trans ?_
  refine (RRblank edge91_0 _ _).trans ?_
  refine (RRblank edge92_0 _ _).trans ?_
  refine (RLblank edge93_0 _ _).trans ?_
  refine (LL edge75_1 _ _).trans ?_
  simp only [copyPoint, copyDone, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more,
    bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem copy_all (u k d z : ℕ) (l : List Bool) :
    ∃ z', Moves (copyPoint u k d z l) (copyDone (k+u) (d+(u+1)) z' l) := by
  induction u generalizing k d z with
  | zero => exact copy_last k d z l
  | succ u ih =>
    obtain ⟨z₁, h₁⟩ := copy_more u k d z l
    obtain ⟨z₂, h₂⟩ := ih (k+1) (d+1) z₁
    rw [show k+(u+1)=k+1+u by omega, show d+(u+1+1)=d+1+(u+1) by omega]
    exact ⟨z₂, h₁.trans h₂⟩

theorem copy_route (i u d : ℕ) (rest : List ℕ) :
    Route (fromRight 49 (i :: rest) u [d+1])
      (fromRight 77 ((u+1) :: i :: rest) (d+(u+1)) []) := by
  apply by_moves
  intro l z
  obtain ⟨z', hz⟩ := copy_all u 0 d z (bits true i (side rest l))
  rw [Nat.zero_add] at hz
  exact ⟨l, z', hz⟩

def modCopy (b r x y a h n p : ℕ) : Stage :=
  fromRight 49 [n+1,h+1,a+1,y+1,x+1,r+1] b [p+1]

def modExit (q r x y a h n p : ℕ) : Stage :=
  fromRight 77 [q,n+1,h+1,a+1,y+1,x+1,r+1] p []

def primeCopy (q r x y a h n p d : ℕ) : Stage :=
  fromRight 49 [q,n+1,h+1,a+1,y+1,x+1,r+1] p [d+1]

def primeExit (q r x y a h n p d : ℕ) : Stage :=
  fromRight 77 [p+1,q,n+1,h+1,a+1,y+1,x+1,r+1] d []

theorem ordinaryIn (q r x n : ℕ) (hq : 2 ≤ q) :
    Route (selectPass q (r+1) x n) (modCopy (q-1) r x 0 0 n 0 n) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, (((((z - 1) - 1) + 1) + 1) + 1), ?_⟩
  refine (RR edge40_1 _ _).trans ?_
  refine (RR edge44_1 _ _).trans ?_
  refine (crossR edge46_1 r _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 r _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 x _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 x _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 n _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 n _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (RR edge46_1 _ _).trans ?_
  refine (crossR edge46_1 q _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 q _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 n _ _).trans ?_
  refine (RLblank edge46_0 _ _).trans ?_
  refine (turnL 45 n _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RLblank edge47_0 _ _).trans ?_
  refine (LL edge48_1 _ _).trans ?_
  refine (LL edge48_0 _ _).trans ?_
  refine (crossL edge50_1 n _ _).trans ?_
  refine (LL edge50_1 _ _).trans ?_
  refine (LL edge50_0 _ _).trans ?_
  refine (turnL 49 q _ _).trans ?_
  simp only [selectPass, modCopy, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem ordinaryOut (q r x n p : ℕ) (hq : 2 ≤ q) :
    Route (modExit q r x 0 0 n 0 (p+1)) (restoring q r x 0 0 n 0 (p+1)) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
  refine (RL edge77_1 _ _).trans ?_
  refine (LL edge77_1 _ _).trans ?_
  refine (crossL edge77_1 p _ _).trans ?_
  refine (LL edge77_0 _ _).trans ?_
  refine (LL edge76_1 _ _).trans ?_
  refine (LL edge76_1 _ _).trans ?_
  refine (crossL edge76_1 q _ _).trans ?_
  refine (LL edge76_0 _ _).trans ?_
  refine (LL edge14_1 _ _).trans ?_
  refine (LL edge70_0 _ _).trans ?_
  simp only [modExit, restoring, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem advanceIn (q r x y a n p : ℕ) (hq : 2 ≤ q) :
    Route (candidate q r x y (a+1) n p) (modCopy (q-1) r x y a 0 n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, (((((z - 1) - 1) + 1) + 1) + 1), ?_⟩
  refine (RR edge79_1 _ _).trans ?_
  refine (RR edge119_1 _ _).trans ?_
  refine (crossR edge46_1 a _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 a _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 n _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 n _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (RR edge46_1 _ _).trans ?_
  refine (crossR edge46_1 q _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 q _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 p _ _).trans ?_
  refine (RLblank edge46_0 _ _).trans ?_
  refine (turnL 45 p _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RLblank edge47_0 _ _).trans ?_
  refine (LL edge48_1 _ _).trans ?_
  refine (LL edge48_0 _ _).trans ?_
  refine (crossL edge50_1 p _ _).trans ?_
  refine (LL edge50_1 _ _).trans ?_
  refine (LL edge50_0 _ _).trans ?_
  refine (turnL 49 q _ _).trans ?_
  simp only [candidate, modCopy, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem advanceOut (q r x y a n p : ℕ) (hq : 2 ≤ q) (hn : 0 < n) :
    Route (modExit q r x y a 0 n (p+1)) (primeTest q r x y a n (p+1)) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ t, n = t + 1 := ⟨n-1, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
  refine (RL edge77_1 _ _).trans ?_
  refine (LL edge77_1 _ _).trans ?_
  refine (crossL edge77_1 p _ _).trans ?_
  refine (LL edge77_0 _ _).trans ?_
  refine (LL edge76_1 _ _).trans ?_
  refine (LL edge76_1 _ _).trans ?_
  refine (crossL edge76_1 q _ _).trans ?_
  refine (LL edge76_0 _ _).trans ?_
  refine (LL edge14_1 _ _).trans ?_
  refine (LL edge70_1 _ _).trans ?_
  refine (crossL edge72_1 n _ _).trans ?_
  refine (LL edge72_0 _ _).trans ?_
  refine (LL edge19_1 _ _).trans ?_
  refine (LR edge71_0 _ _).trans ?_
  refine (RR edge26_1 _ _).trans ?_
  refine (RR edge26_0 _ _).trans ?_
  refine (crossR edge25_1 n _ _).trans ?_
  refine (RR edge25_1 _ _).trans ?_
  refine (RR edge25_1 _ _).trans ?_
  refine (RR edge25_0 _ _).trans ?_
  refine (crossR edge24_1 q _ _).trans ?_
  refine (RR edge24_1 _ _).trans ?_
  refine (RR edge24_1 _ _).trans ?_
  refine (RR edge24_0 _ _).trans ?_
  refine (turnR 23 p _ _).trans ?_
  simp only [modExit, primeTest, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem multiplyIn (q r x y a h n p d : ℕ) (hq : 2 ≤ q) :
    Route (multiplying q r (x+1) y a h n p d) (primeCopy q r x y a h n p d) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, (((((z - 1) - 1) + 1) + 1) + 1), ?_⟩
  refine (RR edge42_1 _ _).trans ?_
  refine (RR edge110_1 _ _).trans ?_
  refine (crossR edge46_1 x _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 x _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 y _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 y _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 a _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 a _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 h _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 h _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 n _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 n _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (RR edge46_1 _ _).trans ?_
  refine (crossR edge46_1 q _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 q _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 p _ _).trans ?_
  refine (RL edge46_0 _ _).trans ?_
  refine (turnL 45 p _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RR edge47_1 _ _).trans ?_
  refine (crossR edge46_1 d _ _).trans ?_
  refine (RLblank edge46_0 _ _).trans ?_
  refine (turnL 45 d _ _).trans ?_
  refine (LR edge45_1 _ _).trans ?_
  refine (RR edge45_0 _ _).trans ?_
  refine (RLblank edge47_0 _ _).trans ?_
  refine (LL edge48_1 _ _).trans ?_
  refine (LL edge48_0 _ _).trans ?_
  refine (crossL edge50_1 d _ _).trans ?_
  refine (LL edge50_1 _ _).trans ?_
  refine (LL edge50_0 _ _).trans ?_
  refine (turnL 49 p _ _).trans ?_
  simp only [multiplying, primeCopy, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem multiplyOut (q r x y a h n p d : ℕ) (hq : 2 ≤ q) (hn : 0 < n) :
    Route (primeExit q r x y a h n p (d+1)) (multiplying q r x y a h n p (d+1)) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ t, n = t + 1 := ⟨n-1, by omega⟩
  apply by_moves
  intro l z
  refine ⟨((((l - 1) - 1) + 1) + 1), z, ?_⟩
  refine (RL edge77_1 _ _).trans ?_
  refine (LL edge77_1 _ _).trans ?_
  refine (crossL edge77_1 d _ _).trans ?_
  refine (LL edge77_0 _ _).trans ?_
  refine (LL edge76_1 _ _).trans ?_
  refine (crossL edge76_1 p _ _).trans ?_
  refine (LL edge76_0 _ _).trans ?_
  refine (LL edge14_1 _ _).trans ?_
  refine (LL edge70_1 _ _).trans ?_
  refine (crossL edge72_1 q _ _).trans ?_
  refine (LL edge72_0 _ _).trans ?_
  refine (LL edge19_1 _ _).trans ?_
  refine (LL edge71_1 _ _).trans ?_
  refine (crossL edge73_1 n _ _).trans ?_
  refine (LL edge73_0 _ _).trans ?_
  refine (LL edge74_1 _ _).trans ?_
  refine (crossL edge73_1 h _ _).trans ?_
  refine (LL edge73_0 _ _).trans ?_
  refine (LL edge74_1 _ _).trans ?_
  refine (crossL edge73_1 a _ _).trans ?_
  refine (LL edge73_0 _ _).trans ?_
  refine (LL edge74_1 _ _).trans ?_
  refine (crossL edge73_1 y _ _).trans ?_
  refine (LL edge73_0 _ _).trans ?_
  refine (LL edge74_1 _ _).trans ?_
  refine (crossL edge73_1 x _ _).trans ?_
  refine (LL edge73_0 _ _).trans ?_
  refine (LL edge74_1 _ _).trans ?_
  refine (crossL edge73_1 r _ _).trans ?_
  refine (LLblank edge73_0 _ _).trans ?_
  refine (LRblank edge74_0 _ _).trans ?_
  refine (RR edge75_0 _ _).trans ?_
  refine (crossR edge78_1 r _ _).trans ?_
  refine (RR edge78_1 _ _).trans ?_
  refine (RR edge78_0 _ _).trans ?_
  refine (turnR 42 x _ _).trans ?_
  simp only [primeExit, multiplying, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem mod_route (q r x y a h n p : ℕ) (hq : 2 ≤ q) :
    Route (modCopy (q-1) r x y a h n p) (modExit q r x y a h n (p+q)) := by
  have hc := copy_route (n+1) (q-1) p [h+1,a+1,y+1,x+1,r+1]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hc
  exact hc

theorem ordinary (q r x n : ℕ) (hq : 2 ≤ q) :
    Route (selectPass q (r+1) x n) (restoring q r x 0 0 n 0 (n+q)) := by
  refine (ordinaryIn q r x n hq).trans ((mod_route q r x 0 0 n 0 n hq).trans ?_)
  rw [show n+q = (n+q-1)+1 by omega]
  exact ordinaryOut q r x n _ hq

theorem advanceCandidate (q r x y a n p : ℕ) (hq : 2 ≤ q) (hn : 0 < n) :
    Route (candidate q r x y (a+1) n p) (primeTest q r x y a n (p+q)) := by
  refine (advanceIn q r x y a n p hq).trans ((mod_route q r x y a 0 n p hq).trans ?_)
  rw [show p+q = (p+q-1)+1 by omega]
  exact advanceOut q r x y a n _ hq hn

theorem multiplyMore (q r x y a h n p d : ℕ) (hq : 2 ≤ q) (hn : 0 < n) :
    Route (multiplying q r (x+1) y a h n p d)
      (multiplying q r x y a h n p (d+(p+1))) := by
  refine (multiplyIn q r x y a h n p d hq).trans ?_
  have hc : Route (primeCopy q r x y a h n p d)
      (primeExit q r x y a h n p (d+(p+1))) :=
    copy_route q p d [n+1,h+1,a+1,y+1,x+1,r+1]
  refine hc.trans ?_
  rw [← Nat.add_assoc]
  exact multiplyOut q r x y a h n p (d+p) hq hn

theorem microcode (q : ℕ) (hq : 2 ≤ q)
    (good : ∀ r x y a n p, 0 < n → 2 ≤ p → Nat.Prime (p+1) →
      Route (primeTest q r x y a n p) (powering q r x y a 0 n p))
    (bad : ∀ r x y a n p, 0 < n → 2 ≤ p → ¬ Nat.Prime (p+1) →
      Route (primeTest q r x y a n p) (candidate q r x y a n p)) :
    Microcode q where
  prepMore := fun r x h n p => prepMore q r x h n p hq
  prepDone := fun r x n => prepDone q r x n hq
  ordinary := fun r x n => ordinary q r x n hq
  finalPass := fun x n => finalPass q x n hq
  doubleMore := fun y h n p => doubleMore q y h n p hq
  doubleDone := fun y n p => doubleDone q y n p hq
  restoreMore := fun r x y a h n p => restoreMore q r x y a h n p hq
  restoreDone := fun r x y a n p => restoreDone q r x y a n p hq
  makeMore := fun r x y a n p => makeMore q r x y a n p hq
  makeDone := fun r x y a n => makeDone q r x y a n hq
  addMore := fun r x y a h n p => addMore q r x y a h n p hq
  addDone := fun r x y a h p => addDone q r x y a h p hq
  advanceCandidate := fun r x y a n p => advanceCandidate q r x y a n p hq
  testPrime := good
  testComposite := bad
  powerMore := fun r x y a h n p => powerMore q r x y a h n p hq
  powerDone := fun r x y h n p => powerDone q r x y h n p hq
  multiplyMore := fun r x y a h n p d => multiplyMore q r x y a h n p d hq
  multiplyDone := fun r y a h n p d => multiplyDone q r y a h n p d hq
  productMore := fun r x y a h n p d => productMore q r x y a h n p d hq
  productDone := fun r x y a h n p => productDone q r x y a h n p hq
  endPass := fun r x y n p => endPass q r x y n p hq
  repeatPass := fun r x n => repeatPass q r x n hq

#print axioms copy_route
#print axioms microcode
end GPArithmetic.M149.Machine.Symbolic
