import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
The binary GIGA_GP_40.tsv machine. There are 40 working states, two
terminal labels and 80 instructions. A true direction means right.
The two halves of the infinite tape are indexed from the head outward.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace GPArithmetic.M40

inductive State where
  | work (q : Fin 40)
  | yes
  | no
  deriving DecidableEq

structure Action where
  write : Bool
  right : Bool
  target : State

def table : Array (Action × Action) := #[
  (⟨false, true, .work 13⟩, ⟨true, true, .work 13⟩), -- 0
  (⟨true, true, .work 16⟩, ⟨true, true, .work 30⟩), -- 1
  (⟨false, true, .work 17⟩, ⟨true, true, .work 17⟩), -- 2
  (⟨false, false, .work 20⟩, ⟨true, false, .work 21⟩), -- 3
  (⟨true, true, .work 18⟩, ⟨true, false, .work 23⟩), -- 4
  (⟨false, false, .work 30⟩, ⟨true, false, .work 27⟩), -- 5
  (⟨false, true, .work 0⟩, ⟨true, false, .work 32⟩), -- 6
  (⟨false, true, .work 0⟩, ⟨true, false, .work 34⟩), -- 7
  (⟨false, false, .work 9⟩, ⟨true, true, .work 0⟩), -- 8
  (⟨false, false, .work 19⟩, ⟨false, false, .work 4⟩), -- 9
  (⟨true, false, .work 11⟩, ⟨true, false, .work 11⟩), -- 10
  (⟨false, false, .work 38⟩, ⟨true, false, .work 36⟩), -- 11
  (⟨false, true, .work 13⟩, ⟨false, false, .work 38⟩), -- 12
  (⟨false, true, .work 8⟩, ⟨true, true, .work 14⟩), -- 13
  (⟨false, true, .work 0⟩, ⟨true, true, .work 29⟩), -- 14
  (⟨true, false, .work 28⟩, ⟨true, true, .work 36⟩), -- 15
  (⟨true, true, .work 18⟩, ⟨true, false, .work 9⟩), -- 16
  (⟨false, true, .work 18⟩, ⟨true, true, .work 30⟩), -- 17
  (⟨true, true, .work 24⟩, ⟨true, true, .work 2⟩), -- 18
  (⟨false, false, .work 22⟩, ⟨true, false, .work 28⟩), -- 19
  (⟨false, false, .work 11⟩, ⟨true, false, .work 22⟩), -- 20
  (⟨false, false, .work 22⟩, ⟨true, true, .work 31⟩), -- 21
  (⟨false, false, .work 3⟩, ⟨true, false, .work 3⟩), -- 22
  (⟨false, false, .work 33⟩, ⟨false, false, .work 26⟩), -- 23
  (⟨false, false, .work 5⟩, ⟨false, true, .work 25⟩), -- 24
  (⟨false, true, .work 19⟩, ⟨false, true, .work 26⟩), -- 25
  (⟨true, false, .work 27⟩, ⟨false, false, .work 7⟩), -- 26
  (⟨false, false, .work 28⟩, ⟨false, false, .work 29⟩), -- 27
  (⟨false, false, .work 5⟩, ⟨true, false, .work 5⟩), -- 28
  (⟨false, true, .work 15⟩, ⟨false, true, .work 30⟩), -- 29
  (⟨false, true, .work 31⟩, ⟨true, false, .work 24⟩), -- 30
  (⟨false, true, .work 1⟩, ⟨true, true, .work 1⟩), -- 31
  (⟨false, false, .work 33⟩, ⟨false, false, .work 33⟩), -- 32
  (⟨false, false, .work 6⟩, ⟨true, false, .work 6⟩), -- 33
  (⟨false, false, .work 35⟩, ⟨false, false, .work 26⟩), -- 34
  (⟨false, false, .work 7⟩, ⟨true, false, .work 7⟩), -- 35
  (⟨false, false, .work 37⟩, ⟨true, true, .work 29⟩), -- 36
  (⟨false, false, .no⟩, ⟨true, false, .work 11⟩), -- 37
  (⟨false, false, .work 39⟩, ⟨false, false, .work 10⟩), -- 38
  (⟨false, false, .yes⟩, ⟨true, false, .work 12⟩) -- 39
]

theorem size_table : table.size = 40 := rfl
def transition (q : Fin 40) (b : Bool) : Action :=
  let line := table[q.val]'(by rw [size_table]; exact q.isLt)
  if b then line.2 else line.1

abbrev Half := ℕ → Bool
def zeros : Half := fun _ => false
def put (b : Bool) (x : Half) : Half
  | 0 => b
  | i + 1 => x i
def tail (x : Half) : Half := fun i => x (i+1)

structure Config where
  state : State
  left : Half
  right : Half

def step (c : Config) : Config :=
  match c.state with
  | .work q =>
    let a := transition q (c.right 0)
    if a.right then
      ⟨a.target, put a.write c.left, tail c.right⟩
    else
      ⟨a.target, tail c.left, put (c.left 0) (put a.write (tail c.right))⟩
  | _ => c

def run : ℕ → Config → Config
  | 0, c => c
  | n+1, c => run n (step c)

theorem run_add (a b : ℕ) (c : Config) : run (a+b) c = run b (run a c) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (step c)

def Moves (c d : Config) : Prop := ∃ t, run t c = d
def Accepts (c : Config) : Prop := ∃ t, (run t c).state = .yes
def Rejects (c : Config) : Prop := ∃ t, (run t c).state = .no

theorem Moves.refl (c : Config) : Moves c c := ⟨0, rfl⟩
theorem Moves.trans {c d e : Config} (h : Moves c d) (g : Moves d e) : Moves c e := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := g
  exact ⟨u+v, by rw [run_add, hu, hv]⟩

theorem Moves.accepts {c d : Config} (h : Moves c d) (hd : Accepts d) : Accepts c := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hd
  exact ⟨u+v, by rw [run_add, hu, hv]⟩

theorem Moves.rejects {c d : Config} (h : Moves c d) (hd : Rejects d) : Rejects c := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hd
  exact ⟨u+v, by rw [run_add, hu, hv]⟩

theorem terminal (c : Config) (h : c.state = .yes ∨ c.state = .no) (n : ℕ) :
    run n c = c := by
  have hs : step c = c := by rcases h with h | h <;> simp [step, h]
  induction n with
  | zero => rfl
  | succ n ih => change run n (step c) = c; rw [hs, ih]

theorem Accepts.not_rejects {c : Config} (h : Accepts c) : ¬ Rejects c := by
  obtain ⟨u, hu⟩ := h
  rintro ⟨v, hv⟩
  have he : run u c = run v c := by
    calc
      _ = run (u+v) c := by rw [run_add, terminal _ (Or.inl hu)]
      _ = _ := by rw [Nat.add_comm, run_add, terminal _ (Or.inr hv)]
  rw [he, hv] at hu
  contradiction

/-- Blank tape is outside the input promise. It accepts after eleven steps. -/
theorem blank_yes : (run 11 ⟨.work 0, zeros, zeros⟩).state = .yes := by rfl

#print axioms blank_yes
end GPArithmetic.M40
