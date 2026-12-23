import RHRed.GIGAGP.M40.Blocks

/-!
Grouping for a row of modulus two.

The first visit marks one denominator cell and one prime cell. The next
visit restores the second denominator cell and both prime cells. Once
the last pair is complete, the return sweep discards the first cell of
each pair. An isolated live cell takes the restore branch instead.
-/

set_option autoImplicit false

namespace GPArithmetic.M40

open Cell

private def gap (k : ℕ) (l : List Cell) := List.replicate k dead ++ l

private theorem gap_cons (k : ℕ) (l : List Cell) :
    gap k (dead :: l) = dead :: gap k l := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons dead) ih

private theorem gap_add (a b : ℕ) (l : List Cell) :
    gap a (gap b l) = gap (b+a) l := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (List.cons dead) ih

private theorem den_step (k n : ℕ) (r : List Cell) :
    den k (n+1) ++ r = gap k (live :: (den k n ++ r)) := by
  unfold gap
  rw [den, List.append_assoc, List.cons_append]

/-- A scan that preserves dead cells can cross an entire gap. -/
private theorem scan_gap (M : List Cell → List Cell → Config)
    (step : ∀ l r, Moves (M (dead :: l) r) (M l (dead :: r)))
    (k : ℕ) (l r : List Cell) : Moves (M (gap k l) r) (M l (gap k r)) := by
  induction k generalizing r with
  | zero => exact Moves.refl _
  | succ k ih =>
    have h := ih (dead :: r)
    rw [gap_cons] at h
    exact (step (gap k l) r).trans h

private theorem group_gap (k : ℕ) (l r : List Cell) :
    Moves (R 1 l (gap k r)) (R 1 (gap k l) r) :=
  scan_gap (fun a b => R 1 b a) (fun a b => r1_dead b a) k r l

/-- An excursion to the prime row and back can be extended across
arbitrary unprocessed slots. The return stops at the nearest cross. -/
private theorem extend_gap (s : Fin 40)
    (back : ∀ l r, Moves (L s (dead :: l) r) (L s l (dead :: r)))
    (k : ℕ) (a b : List Cell)
    (visit : ∀ l, Moves (R 2 l a) (L s l b)) (l : List Cell) :
    Moves (R 2 l (gap k a)) (L s l (gap k b)) := by
  induction k generalizing l with
  | zero => exact visit l
  | succ k ih =>
    refine (r2_dead l (gap k a)).trans ?_
    exact (ih (dead :: l)).trans (back l (gap k b))

private theorem excursion (s : Fin 40)
    (backD : ∀ l r, Moves (L s (dead :: l) r) (L s l (dead :: r)))
    (backL : ∀ l r, Moves (L s (live :: l) r) (L s l (live :: r)))
    (k n : ℕ) (a b : List Cell)
    (visit : ∀ l, Moves (R 2 l a) (L s l b)) (l : List Cell) :
    Moves (R 2 l (den k n ++ a)) (L s l (den k n ++ b)) := by
  induction n generalizing l with
  | zero => exact visit l
  | succ n ih =>
    rw [den_step, den_step]
    refine extend_gap s backD k _ _ ?_ l
    intro m
    refine (r2_live m (den k n ++ a)).trans ?_
    exact (ih (live :: m)).trans (backL m (den k n ++ b))

private def fresh (r : List Cell) := bar :: live :: live :: colon :: r
private def partialRow (r : List Cell) := bar :: counted :: live :: colon :: r

private theorem first_visit (l r : List Cell) :
    Moves (R 2 l (fresh r)) (L 3 l (partialRow r)) := by
  refine (r2_bar _ _).trans ?_
  refine (r31_live _ _).trans ?_
  refine (r25_live _ _).trans ?_
  refine (l3_counted _ _).trans ?_
  exact l3_bar _ _

private theorem second_visit (l r : List Cell) :
    Moves (R 2 l (partialRow r)) (L 5 l (fresh r)) := by
  refine (r2_bar _ _).trans ?_
  refine (r31_counted _ _).trans ?_
  refine (r31_live _ _).trans ?_
  refine (r25_colon _ _).trans ?_
  refine (l5_counted _ _).trans ?_
  refine (l5_counted _ _).trans ?_
  exact l5_bar _ _

private theorem mark_first (k n : ℕ) (l r : List Cell) :
    Moves (R 1 l (den k (n+1) ++ fresh r))
      (R 1 (cross :: gap k l) (den k n ++ partialRow r)) := by
  rw [den_step]
  refine (group_gap k l _).trans ?_
  refine (r1_live _ _).trans ?_
  refine (excursion 3 l3_dead l3_live k n (fresh r) (partialRow r)
    (fun m => first_visit m r) _).trans ?_
  exact l3_cross _ _

private theorem mark_second (k n : ℕ) (l r : List Cell) :
    Moves (R 1 l (den k (n+1) ++ partialRow r))
      (R 1 (live :: gap k l) (den k n ++ fresh r)) := by
  rw [den_step]
  refine (group_gap k l _).trans ?_
  refine (r1_live _ _).trans ?_
  refine (excursion 5 l5_dead l5_live k n (partialRow r) (fresh r)
    (fun m => second_visit m r) _).trans ?_
  exact l5_cross _ _

private theorem mark_pair (k n : ℕ) (l r : List Cell) :
    Moves (R 1 l (den k (n+2) ++ fresh r))
      (R 1 (live :: gap k (cross :: gap k l)) (den k n ++ fresh r)) :=
  (mark_first k (n+1) l r).trans (mark_second k n _ r)

/-- The gap behind a retained cell consists of two previous gaps
and the discarded cell at their junction. -/
private theorem commit_pair (k : ℕ) (l r : List Cell) :
    Moves (L 6 (gap k (cross :: gap k l)) (live :: r))
      (L 6 l (gap (k+k+1) (live :: r))) := by
  refine (scan_gap (L 6) l6_dead k _ _).trans ?_
  refine (l6_cross _ _).trans ?_
  have h := scan_gap (L 6) l6_dead k l (dead :: gap k (live :: r))
  rw [gap_cons, gap_add] at h
  exact h

/-- Process the remaining pairs, resolve at the right boundary and
commit exactly those pairs on the return trip. -/
private theorem paired_return (k n : ℕ) (l r : List Cell) :
    Moves (R 1 l (den k (2 * (n+1)) ++ fresh r))
      (L 6 l (den (k+k+1) (n+1) ++ fresh r)) := by
  induction n generalizing l with
  | zero =>
    refine (mark_pair k 0 l r).trans ?_
    refine (r1_bar _ _).trans ?_
    refine (l4_live _ _).trans ?_
    rw [den_step]
    exact commit_pair k l (fresh r)
  | succ n ih =>
    rw [Nat.mul_succ]
    refine (mark_pair k (2 * (n+1)) l r).trans ?_
    refine (ih _).trans ?_
    refine (l6_live _ _).trans ?_
    rw [den_step (k+k+1) (n+1)]
    exact commit_pair k l _

theorem divide_pair (k n : ℕ) (r : List Cell) :
    Moves (R 1 [] (den k (2 * (n + 1)) ++ [bar,live,live,colon] ++ r))
      (R 0 [] (den (k+k+1) (n+1) ++ [bar,live,live,colon] ++ r)) := by
  rw [List.append_assoc, List.append_assoc]
  exact (paired_return k n [] r).trans (l6_blank _)

theorem divide_one (k : ℕ) (r : List Cell) :
    Moves (R 1 [] (den k 1 ++ [bar,live,live,colon] ++ r))
      (R 0 [] (den k 1 ++ [bar,counted,live,colon] ++ r)) := by
  rw [List.append_assoc, List.append_assoc]
  refine (mark_first k 0 [] r).trans ?_
  refine (r1_bar _ _).trans ?_
  refine (l4_cross _ _).trans ?_
  refine (scan_gap (L 7) l7_dead k [] _).trans ?_
  rw [den_step k 0]
  exact l7_blank _

#print axioms divide_pair
#print axioms divide_one

end GPArithmetic.M40
