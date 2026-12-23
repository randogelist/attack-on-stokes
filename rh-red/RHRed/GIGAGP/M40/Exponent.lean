import RHRed.GIGAGP.M40.Blocks

/-!
The exponent loop for a single row at prime 2. At the start of a pass
the first prime cell may still be counted. Rewind restores it on the
way back. On exhaustion, erase handles either value and the final scan
accepts a denominator with one remaining live cell.
-/

set_option autoImplicit false
namespace GPArithmetic.M40
open Cell

/-- Cross a run of discarded cells twice. The return phase is either
rewind or the final check for a second live cell. -/
private theorem acrossDead (s : Fin 40)
    (back : ∀ l r : List Cell, Moves (L s (dead :: l) r) (L s l (dead :: r)))
    (k : ℕ) (u v : List Cell)
    (h : ∀ l, Moves (R 0 l u) (L s l v)) (l : List Cell) :
    Moves (R 0 l (List.replicate k dead ++ u))
      (L s l (List.replicate k dead ++ v)) := by
  induction k generalizing l with
  | zero => exact h l
  | succ k ih =>
    exact (r0_dead l _).trans ((ih (dead :: l)).trans (back l _))

private theorem acrossDen (k n : ℕ) (u v : List Cell)
    (h : ∀ l, Moves (R 0 l u) (L 5 l v)) (l : List Cell) :
    Moves (R 0 l (den k n ++ u)) (L 5 l (den k n ++ v)) := by
  induction n generalizing l with
  | zero => exact h l
  | succ n ih =>
    simp only [den, List.append_assoc, List.cons_append]
    refine acrossDead 5 l5_dead k _ _ ?_ l
    intro w
    exact (r0_live w _).trans ((ih (live :: w)).trans (l5_live w _))

private theorem startPrime (x : Cell) (hx : x = live ∨ x = counted) (l r : List Cell) :
    Moves (R 0 l (x :: r)) (R 0 (x :: l) r) := by
  rcases hx with rfl | rfl
  · exact r0_live l r
  · exact r0_counted l r

private theorem rewindPrime (x : Cell) (hx : x = live ∨ x = counted) (l r : List Cell) :
    Moves (L 5 (x :: l) r) (L 5 l (live :: r)) := by
  rcases hx with rfl | rfl
  · exact l5_live l r
  · exact l5_counted l r

private theorem consumeUnit (c : ℕ) (l r : List Cell) :
    Moves (R 29 l (List.replicate c colon ++ live :: r))
      (L 5 l (List.replicate (c+1) colon ++ r)) := by
  induction c generalizing l with
  | zero => exact r29_live l r
  | succ c ih =>
    exact (r29_colon l _).trans ((ih (colon :: l)).trans (l5_colon l _))

private theorem consumeRow (c e : ℕ) (x : Cell) (hx : x = live ∨ x = counted)
    (l : List Cell) :
    Moves (R 0 l (row x c (e+1))) (L 5 l (row live (c+1) e)) := by
  simp only [row, List.cons_append, List.nil_append, List.append_assoc]
  refine (r0_bar l _).trans ?_
  refine (startPrime x hx _ _).trans ?_
  refine (r0_live _ _).trans ?_
  refine (r0_colon _ _).trans ?_
  refine (consumeUnit c _ (List.replicate e live ++ [bar])).trans ?_
  refine (l5_colon _ _).trans ?_
  refine (l5_live _ _).trans ?_
  refine (rewindPrime x hx _ _).trans ?_
  exact l5_bar l _

/-- Consume one exponent unit and reach the group phase with both prime
cells live. The denominator is unchanged, including all discarded cells. -/
theorem consume (k n c e : ℕ) (x : Cell) (hx : x = live ∨ x = counted) :
    Moves (R 0 [] (den k n ++ row x c (e+1)))
      (R 1 [] (den k n ++ row live (c+1) e)) :=
  (acrossDen k n _ _ (consumeRow c e x hx) []).trans (l5_blank _)

private theorem erasePrime (x : Cell) (hx : x = live ∨ x = counted) (l r : List Cell) :
    Moves (L 38 (x :: l) r) (L 38 l (bar :: r)) := by
  rcases hx with rfl | rfl
  · exact l38_live l r
  · exact l38_counted l r

private theorem eraseUnits (c : ℕ) (l : List Cell) :
    Moves (R 29 l (List.replicate c colon ++ [bar]))
      (L 38 l (List.replicate c bar ++ [bar])) := by
  induction c generalizing l with
  | zero => exact r29_bar l []
  | succ c ih =>
    exact (r29_colon l _).trans ((ih (colon :: l)).trans (l38_colon l _))

/-- The two prime cells, row colon and all consumed units become bars.
The leading and trailing bars retain their values. -/
private theorem retireRow (c : ℕ) (x : Cell) (hx : x = live ∨ x = counted)
    (l : List Cell) :
    Moves (R 0 l (row x c 0))
      (R 0 (bar :: l) (List.replicate (c+3) bar ++ [bar])) := by
  simp only [row, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc]
  refine (r0_bar l _).trans ?_
  refine (startPrime x hx _ _).trans ?_
  refine (r0_live _ _).trans ?_
  refine (r0_colon _ _).trans ?_
  refine (eraseUnits c _).trans ?_
  refine (l38_colon _ _).trans ?_
  refine (l38_live _ _).trans ?_
  refine (erasePrime x hx _ _).trans ?_
  exact l38_bar l _

private theorem finalBars (m : ℕ) (l : List Cell) :
    Moves (R 0 l (List.replicate m bar ++ [bar]))
      (L 22 l (List.replicate m bar ++ [bar])) := by
  induction m generalizing l with
  | zero =>
    exact (r0_bar l []).trans ((r0_blank _).trans (l22_bar l []))
  | succ m ih =>
    exact (r0_bar l _).trans ((ih (bar :: l)).trans (l22_bar l _))

private theorem finalLive (c : ℕ) (x : Cell) (hx : x = live ∨ x = counted)
    (l : List Cell) :
    Moves (R 0 l (live :: row x c 0))
      (L 11 l (live :: bar :: (List.replicate (c+3) bar ++ [bar]))) := by
  refine (r0_live l _).trans ?_
  refine (retireRow c x hx _).trans ?_
  refine (finalBars (c+3) _).trans ?_
  refine (l22_bar _ _).trans ?_
  exact l22_live l _

/-- On exhaustion, a single live denominator mark gives YES after the
row is retired, even if the last attempt left its first prime cell counted. -/
theorem finish (k c : ℕ) (x : Cell) (hx : x = live ∨ x = counted) :
    Accepts (R 0 [] (den k 1 ++ row x c 0)) := by
  have h := acrossDead 11 l11_dead k _ _ (finalLive c x hx) []
  simpa only [den, List.append_assoc, List.cons_append, List.nil_append] using
    h.accepts (l11_blank _)

#print axioms consume
#print axioms finish
end GPArithmetic.M40
