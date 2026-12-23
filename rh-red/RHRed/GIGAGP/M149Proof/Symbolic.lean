import RHRed.GIGAGP.M149Proof.Registers

/-! Local traversal rules for the two directions of a symbolic computation.
An oriented view keeps the scanned cell in the list ahead of the head. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace GPArithmetic.M149.Machine.Symbolic

def R := atState
def L (s : State) (l r : List Bool) := atState s l.tail (l.headD false :: r)
def Moves (c d : Config) : Prop := ∃ t, run t c = d

theorem Moves.refl (c : Config) : Moves c c := ⟨0, rfl⟩
theorem Moves.trans {a b c : Config} (h : Moves a b) (g : Moves b c) : Moves a c := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  exact ⟨i + j, by rw [run_add, hi, hj]⟩

theorem by_moves {a b : Stage} (h : ∀ l z, ∃ u v, Moves (a l z) (b u v)) :
    Route a b := by
  intro l z
  obtain ⟨u, v, t, ht⟩ := h l z
  exact ⟨t, u, v, ht⟩

theorem bits_zero (b : Bool) (l : List Bool) : bits b 0 l = l := by rfl
theorem bits_succ (b : Bool) (n : ℕ) (l : List Bool) :
    bits b (n+1) l = b :: bits b n l := by rfl
theorem bits_flip (b : Bool) (n : ℕ) (l : List Bool) :
    bits b n (b :: l) = b :: bits b n l := bits_cons _ _ _
theorem L_cons (s : State) (b : Bool) (l r : List Bool) :
    L s (b :: l) r = atState s l (b :: r) := by rfl

variable {s u : State} {b w : Bool}

theorem RR (h : transition s b = ⟨w, true, some u⟩) (l r : List Bool) :
    Moves (R s l (b :: r)) (R u (w :: l) r) := by
  refine ⟨1, ?_⟩
  change step (R s l (b :: r)) = _
  simp [step, R, L, atState, List.headD, h]

theorem RRblank (h : transition s false = ⟨w, true, some u⟩) (z : ℕ) (l : List Bool) :
    Moves (R s l (bits false z [])) (R u (w :: l) (bits false (z-1) [])) := by
  cases z <;> refine ⟨1, ?_⟩ <;> simp [run, step, R, L, atState, bits, List.headD, h]

theorem RL (h : transition s b = ⟨w, false, some u⟩) (l r : List Bool) :
    Moves (R s l (b :: r)) (L u l (w :: r)) := by
  refine ⟨1, ?_⟩
  change step (R s l (b :: r)) = _
  simp [step, R, L, atState, List.headD, h]

theorem RLblank (h : transition s false = ⟨w, false, some u⟩) (z : ℕ) (l : List Bool) :
    Moves (R s l (bits false z [])) (L u l (w :: (bits false (z-1) []))) := by
  cases z <;> refine ⟨1, ?_⟩ <;> simp [run, step, R, L, atState, bits, List.headD, h]

theorem LR (h : transition s b = ⟨w, true, some u⟩) (l r : List Bool) :
    Moves (L s (b :: l) r) (R u (w :: l) r) := by
  refine ⟨1, ?_⟩
  change step (L s (b :: l) r) = _
  simp [step, R, L, atState, List.headD, h]

theorem LRblank (h : transition s false = ⟨w, true, some u⟩) (z : ℕ) (r : List Bool) :
    Moves (L s (bits false z []) r) (R u (w :: (bits false (z-1) [])) r) := by
  cases z <;> refine ⟨1, ?_⟩ <;> simp [run, step, R, L, atState, bits, List.headD, h]

theorem LL (h : transition s b = ⟨w, false, some u⟩) (l r : List Bool) :
    Moves (L s (b :: l) r) (L u l (w :: r)) := by
  refine ⟨1, ?_⟩
  change step (L s (b :: l) r) = _
  simp [step, R, L, atState, List.headD, h]

theorem LLblank (h : transition s false = ⟨w, false, some u⟩) (z : ℕ) (r : List Bool) :
    Moves (L s (bits false z []) r) (L u (bits false (z-1) []) (w :: r)) := by
  cases z <;> refine ⟨1, ?_⟩ <;> simp [run, step, R, L, atState, bits, List.headD, h]

theorem crossR (h : transition s b = ⟨w, true, some s⟩) (n : ℕ) (l r : List Bool) :
    Moves (R s l (bits b n r)) (R s (bits w n l) r) := by
  induction n generalizing l with
  | zero => exact Moves.refl _
  | succ n ih =>
    refine (RR h l (bits b n r)).trans ?_
    have ht := ih (w :: l)
    rw [bits_cons] at ht
    exact ht

theorem crossL (h : transition s b = ⟨w, false, some s⟩) (n : ℕ) (l r : List Bool) :
    Moves (L s (bits b n l) r) (L s l (bits w n r)) := by
  induction n generalizing r with
  | zero => exact Moves.refl _
  | succ n ih =>
    refine (LL h (bits b n l) r).trans ?_
    have ht := ih (w :: r)
    rw [bits_cons] at ht
    exact ht

theorem turnL (t : State) (n : ℕ) (l r : List Bool) :
    Moves (L t (bits true n (true :: l)) r) (L t (true :: bits true n l) r) := by
  rw [bits_flip]
  exact Moves.refl _

theorem turnR (t : State) (n : ℕ) (l r : List Bool) :
    Moves (R t l (bits true n (true :: r))) (R t l (true :: bits true n r)) := by
  rw [bits_flip]
  exact Moves.refl _

theorem bits_one (b : Bool) (l : List Bool) : bits b 1 l = b :: l := by rfl
theorem bits_two (b : Bool) (l : List Bool) : bits b 2 l = b :: b :: l := by rfl
theorem bits_two_more (b : Bool) (n : ℕ) (l : List Bool) :
    bits b (n+2) l = b :: b :: bits b n l := by rfl

end GPArithmetic.M149.Machine.Symbolic
