import RHRed.GIGAGP.M40.Binary

/-! Block semantics of simulation_40.tsv. Every local move is proved by
executing the actual bits with arbitrary left and right environments. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace GPArithmetic.M40

inductive Cell where
  | live | bar | colon | dead | counted | cross
  deriving DecidableEq, Repr
open Cell

def bits : Cell → Bool × Bool × Bool
  | live    => (false,false,true)
  | bar     => (false,true,false)
  | colon   => (false,true,true)
  | dead    => (true,false,true)
  | counted => (true,true,false)
  | cross   => (true,true,true)

def leftBits : List Cell → Half
  | [] => zeros
  | x :: xs =>
    let t := bits x
    put t.2.2 (put t.2.1 (put t.1 (leftBits xs)))

def rightBits : List Cell → Half
  | [] => zeros
  | x :: xs =>
    let t := bits x
    put t.1 (put t.2.1 (put t.2.2 (rightBits xs)))

def R (q : Fin 40) (l r : List Cell) : Config :=
  ⟨.work q, leftBits l, rightBits r⟩
def L (q : Fin 40) (l r : List Cell) : Config :=
  ⟨.work q, tail (leftBits l), put (leftBits l 0) (rightBits r)⟩

/-- Each remaining live denominator mark follows k dead cells. -/
def den (k : ℕ) : ℕ → List Cell
  | 0 => []
  | n+1 => List.replicate k dead ++ live :: den k n

/-- x is the first prime mark, c counts spent units, e counts unspent units. -/
def row (x : Cell) (c e : ℕ) : List Cell :=
  [bar,x,live,colon] ++ (List.replicate c colon ++ List.replicate e live ++ [bar])

private theorem put_zero : put false zeros = zeros := by
  funext n
  cases n <;> rfl

theorem r0_live (l r : List Cell) :
    Moves (R 0 l (live :: r)) (R 0 (live :: l) r) := ⟨3, rfl⟩

theorem r0_dead (l r : List Cell) :
    Moves (R 0 l (dead :: r)) (R 0 (dead :: l) r) := ⟨3, rfl⟩

theorem r0_bar (l r : List Cell) :
    Moves (R 0 l (bar :: r)) (R 0 (bar :: l) r) := ⟨3, rfl⟩

theorem r0_counted (l r : List Cell) :
    Moves (R 0 l (counted :: r)) (R 0 (counted :: l) r) := ⟨3, rfl⟩

theorem r0_colon (l r : List Cell) :
    Moves (R 0 l (colon :: r)) (R 29 (colon :: l) r) := ⟨3, rfl⟩

theorem r0_blank (l : List Cell) :
    Moves (R 0 l []) (L 22 l []) := by
  refine ⟨5, ?_⟩
  have he : run 5 (R 0 l []) = ⟨.work 22, tail (leftBits l), put (leftBits l 0) (put false (put false (put false zeros)))⟩ := by rfl
  simp only [he, put_zero]
  rfl

theorem r29_colon (l r : List Cell) :
    Moves (R 29 l (colon :: r)) (R 29 (colon :: l) r) := ⟨3, rfl⟩

theorem r29_live (l r : List Cell) :
    Moves (R 29 l (live :: r)) (L 5 l (colon :: r)) := ⟨3, rfl⟩

theorem r29_bar (l r : List Cell) :
    Moves (R 29 l (bar :: r)) (L 38 l (bar :: r)) := ⟨5, rfl⟩

theorem l38_live (l r : List Cell) :
    Moves (L 38 (live :: l) r) (L 38 l (bar :: r)) := ⟨3, rfl⟩

theorem l38_colon (l r : List Cell) :
    Moves (L 38 (colon :: l) r) (L 38 l (bar :: r)) := ⟨3, rfl⟩

theorem l38_counted (l r : List Cell) :
    Moves (L 38 (counted :: l) r) (L 38 l (bar :: r)) := ⟨3, rfl⟩

theorem l38_bar (l r : List Cell) :
    Moves (L 38 (bar :: l) r) (R 0 (bar :: l) r) := ⟨5, rfl⟩

theorem l5_dead (l r : List Cell) :
    Moves (L 5 (dead :: l) r) (L 5 l (dead :: r)) := ⟨3, rfl⟩

theorem l5_live (l r : List Cell) :
    Moves (L 5 (live :: l) r) (L 5 l (live :: r)) := ⟨3, rfl⟩

theorem l5_colon (l r : List Cell) :
    Moves (L 5 (colon :: l) r) (L 5 l (colon :: r)) := ⟨5, rfl⟩

theorem l5_bar (l r : List Cell) :
    Moves (L 5 (bar :: l) r) (L 5 l (bar :: r)) := ⟨3, rfl⟩

theorem l5_counted (l r : List Cell) :
    Moves (L 5 (counted :: l) r) (L 5 l (live :: r)) := ⟨7, rfl⟩

theorem l5_blank (r : List Cell) :
    Moves (L 5 [] r) (R 1 [] r) := by
  refine ⟨3, ?_⟩
  have he : run 3 (L 5 [] r) = ⟨.work 1, put false (put false zeros), rightBits r⟩ := by rfl
  simp only [he, put_zero]
  rfl

theorem r1_dead (l r : List Cell) :
    Moves (R 1 l (dead :: r)) (R 1 (dead :: l) r) := ⟨3, rfl⟩

theorem r1_live (l r : List Cell) :
    Moves (R 1 l (live :: r)) (R 2 (cross :: l) r) := ⟨3, rfl⟩

theorem r1_bar (l r : List Cell) :
    Moves (R 1 l (bar :: r)) (L 4 l (bar :: r)) := ⟨3, rfl⟩

theorem r2_live (l r : List Cell) :
    Moves (R 2 l (live :: r)) (R 2 (live :: l) r) := ⟨3, rfl⟩

theorem r2_dead (l r : List Cell) :
    Moves (R 2 l (dead :: r)) (R 2 (dead :: l) r) := ⟨3, rfl⟩

theorem r2_bar (l r : List Cell) :
    Moves (R 2 l (bar :: r)) (R 31 (bar :: l) r) := ⟨3, rfl⟩

theorem r31_bar (l r : List Cell) :
    Moves (R 31 l (bar :: r)) (R 31 (bar :: l) r) := ⟨3, rfl⟩

theorem r31_counted (l r : List Cell) :
    Moves (R 31 l (counted :: r)) (R 31 (counted :: l) r) := ⟨3, rfl⟩

theorem r31_live (l r : List Cell) :
    Moves (R 31 l (live :: r)) (R 25 (counted :: l) r) := ⟨7, rfl⟩

theorem r25_live (l r : List Cell) :
    Moves (R 25 l (live :: r)) (L 3 l (live :: r)) := ⟨3, rfl⟩

theorem r25_colon (l r : List Cell) :
    Moves (R 25 l (colon :: r)) (L 5 l (colon :: r)) := ⟨3, rfl⟩

theorem l3_counted (l r : List Cell) :
    Moves (L 3 (counted :: l) r) (L 3 l (counted :: r)) := ⟨3, rfl⟩

theorem l3_dead (l r : List Cell) :
    Moves (L 3 (dead :: l) r) (L 3 l (dead :: r)) := ⟨3, rfl⟩

theorem l3_live (l r : List Cell) :
    Moves (L 3 (live :: l) r) (L 3 l (live :: r)) := ⟨3, rfl⟩

theorem l3_bar (l r : List Cell) :
    Moves (L 3 (bar :: l) r) (L 3 l (bar :: r)) := ⟨3, rfl⟩

theorem l3_cross (l r : List Cell) :
    Moves (L 3 (cross :: l) r) (R 1 (cross :: l) r) := ⟨3, rfl⟩

theorem l4_live (l r : List Cell) :
    Moves (L 4 (live :: l) r) (L 6 l (live :: r)) := ⟨3, rfl⟩

theorem l4_cross (l r : List Cell) :
    Moves (L 4 (cross :: l) r) (L 7 l (live :: r)) := ⟨3, rfl⟩

theorem l5_cross (l r : List Cell) :
    Moves (L 5 (cross :: l) r) (R 1 (live :: l) r) := ⟨5, rfl⟩

theorem l6_live (l r : List Cell) :
    Moves (L 6 (live :: l) r) (L 6 l (live :: r)) := ⟨3, rfl⟩

theorem l6_cross (l r : List Cell) :
    Moves (L 6 (cross :: l) r) (L 6 l (dead :: r)) := ⟨3, rfl⟩

theorem l6_dead (l r : List Cell) :
    Moves (L 6 (dead :: l) r) (L 6 l (dead :: r)) := ⟨3, rfl⟩

theorem l6_blank (r : List Cell) :
    Moves (L 6 [] r) (R 0 [] r) := by
  refine ⟨1, ?_⟩
  have he : run 1 (L 6 [] r) = ⟨.work 0, put false zeros, rightBits r⟩ := by rfl
  simp only [he, put_zero]
  rfl

theorem l7_live (l r : List Cell) :
    Moves (L 7 (live :: l) r) (L 7 l (live :: r)) := ⟨3, rfl⟩

theorem l7_cross (l r : List Cell) :
    Moves (L 7 (cross :: l) r) (L 7 l (live :: r)) := ⟨3, rfl⟩

theorem l7_dead (l r : List Cell) :
    Moves (L 7 (dead :: l) r) (L 7 l (dead :: r)) := ⟨3, rfl⟩

theorem l7_blank (r : List Cell) :
    Moves (L 7 [] r) (R 0 [] r) := by
  refine ⟨1, ?_⟩
  have he : run 1 (L 7 [] r) = ⟨.work 0, put false zeros, rightBits r⟩ := by rfl
  simp only [he, put_zero]
  rfl

theorem l22_bar (l r : List Cell) :
    Moves (L 22 (bar :: l) r) (L 22 l (bar :: r)) := ⟨3, rfl⟩

theorem l22_live (l r : List Cell) :
    Moves (L 22 (live :: l) r) (L 11 l (live :: r)) := ⟨3, rfl⟩

theorem l11_dead (l r : List Cell) :
    Moves (L 11 (dead :: l) r) (L 11 l (dead :: r)) := ⟨3, rfl⟩

theorem l11_live (l r : List Cell) :
    Rejects (L 11 (live :: l) r) := ⟨3, rfl⟩

theorem l11_blank (r : List Cell) :
    Accepts (L 11 [] r) := ⟨3, rfl⟩

#print axioms l11_blank
#print axioms r0_blank
end GPArithmetic.M40
