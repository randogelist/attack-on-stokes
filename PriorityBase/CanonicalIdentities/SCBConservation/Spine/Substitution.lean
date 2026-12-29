import SCBConservation.Spine.Syntax

set_option autoImplicit false

namespace SCBConservation

/-- Replace a variable occurrence in an atomic formula. -/
def F.subVar (x y i : ℕ) : ℕ := if i = x then y else i

/-- Replace free occurrences of x by y. A binder for x stops the recursion. -/
def F.sub (x y : ℕ) : F → F
  | .bot => .bot
  | .eqv i j => .eqv (F.subVar x y i) (F.subVar x y j)
  | .mem i j => .mem (F.subVar x y i) (F.subVar x y j)
  | .imp p q => .imp (F.sub x y p) (F.sub x y q)
  | .all i p => if x = i then .all i p else .all i (F.sub x y p)

/-- No replaced occurrence becomes bound. In particular a binder for y
is harmless if x has no free occurrence in its body. -/
def F.safe (x y : ℕ) : F → Prop
  | .bot => True
  | .eqv _ _ => True
  | .mem _ _ => True
  | .imp p q => F.safe x y p ∧ F.safe x y q
  | .all i p => x ≠ i → (F.free x p → y ≠ i) ∧ F.safe x y p

private theorem update_swap (M : World) (ρ : Env M) (x i : ℕ) (a b : M.carrier)
    (hxi : x ≠ i) :
    Function.update (Function.update ρ x a) i b =
      Function.update (Function.update ρ i b) x a := by
  funext k
  by_cases hk : k = x
  · subst k
    simp [Function.update, hxi]
  · by_cases hki : k = i
    · subst k
      simp [Function.update, hk]
    · simp [Function.update, hk, hki]

private theorem read_subVar (M : World) (ρ : Env M) (x y i : ℕ) :
    ρ (F.subVar x y i) = Function.update ρ x (ρ y) i := by
  unfold F.subVar
  by_cases hi : i = x
  · subst i
    simp [Function.update]
  · simp [Function.update, hi]

/-- Changing the value assigned to a variable absent from the free
variables of a formula preserves its truth. -/
theorem eval_fresh (M : World) (ρ : Env M) (p : F) (x : ℕ) (a : M.carrier)
    (h : ¬ F.free x p) : eval M p (Function.update ρ x a) ↔ eval M p ρ := by
  apply eval_agree M p (Function.update ρ x a) ρ
  intro i hi
  have hix : i ≠ x := by
    intro e
    subst i
    exact h hi
  rw [Function.update_of_ne hix]

/-- The semantics of capture-free variable substitution. -/
theorem eval_sub (M : World) (ρ : Env M) (p : F) (x y : ℕ)
    (h : F.safe x y p) :
    eval M (F.sub x y p) ρ ↔ eval M p (Function.update ρ x (ρ y)) := by
  induction p generalizing ρ with
  | bot => simp only [F.sub, eval]
  | eqv i j => simp only [F.sub, eval, read_subVar M ρ x y]
  | mem i j => simp only [F.sub, eval, read_subVar M ρ x y]
  | imp p q ihp ihq =>
    rw [F.safe] at h
    simp only [F.sub, eval, ihp ρ h.1, ihq ρ h.2]
  | all i p ih =>
    rw [F.sub]
    by_cases hxi : x = i
    · rw [if_pos hxi]
      have hf : ¬ F.free x (.all i p) := by
        rw [F.free]
        exact fun e => e.1 hxi
      exact (eval_fresh M ρ (.all i p) x (ρ y) hf).symm
    · rw [if_neg hxi]
      rw [F.safe] at h
      obtain ⟨hc, hp⟩ := h hxi
      simp only [eval]
      refine forall_congr' fun a => ?_
      rw [update_swap M ρ x i (ρ y) a hxi]
      have hs := ih (Function.update ρ i a) hp
      by_cases hy : y = i
      · have hn : ¬ F.free x p := fun e => hc e hy
        exact hs.trans ((eval_fresh M (Function.update ρ i a) p x
          (Function.update ρ i a y) hn).trans
          (eval_fresh M (Function.update ρ i a) p x (ρ y) hn).symm)
      · rw [Function.update_of_ne hy] at hs
        exact hs

end SCBConservation
