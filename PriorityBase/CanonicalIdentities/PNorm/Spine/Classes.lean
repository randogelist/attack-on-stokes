import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic

/-! Definition-only extraction of PNorm revision 13, with P_subset_NP.
The declarations below come from Common, Words, WordMachine and Classes.
The one-tape step relation, clock, output size and exact certificate length
are unchanged. There is no Cook-Levin or complexity separation premise. -/

set_option autoImplicit false

noncomputable section
namespace PNorm
open Turing Polynomial

abbrev Bits := ℕ → Bool

def val (f : Bits) (x : ℕ) : ℝ := if f x then 1 else 0

abbrev Word := List Bool

/-- If the current code plus one is m, the new value plus one is 2*m+b. -/
def appendBit (a : ℕ) (b : Bool) : ℕ := 2 * a + (if b then 2 else 1)

def rank (w : Word) : ℕ := w.foldl appendBit 0

abbrev Sym := Option Bool
abbrev Cell := Tape Sym
abbrev Instr := TM0.Stmt Sym
abbrev Code (Q : Type) := Q → Sym → Option (Q × Instr)

def tapeOf (w : Word) : Cell := Tape.mk₁ (w.map some)

def act (t : Cell) : Instr → Cell
  | .write a => t.write a
  | .move d => t.move d

/-- Exact number of non-halting TM0 instructions followed by a halt. -/
inductive Run {Q : Type} (m : Code Q) : Q → Cell → ℕ → Cell → Prop where
  | stop {q : Q} {t : Cell} (h : m q t.head = none) : Run m q t 0 t
  | advance {q q' : Q} {t u : Cell} {a : Instr} {k : ℕ}
      (h : m q t.head = some (q', a)) (r : Run m q' (act t a) k u) :
      Run m q t (k + 1) u

/-- Deterministic polynomial-time word transducers with finite control. -/
def Poly (f : Word → Word) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (m : Code Q) (q : Q) (p : Polynomial ℕ),
    Monotone (fun n => p.eval n) ∧
    ∀ x : Word, ∃ k : ℕ, Run m q (tapeOf x) k (tapeOf (f x)) ∧
      k ≤ p.eval x.length ∧ (f x).length ≤ p.eval x.length

def P : Set Bits := {f | Poly (fun w : Word => [f (rank w)])}

/-- The exact-length certificate convention. The length of a whole word
is n + q(n), strictly increasing in n for a natural polynomial q.
The fixed witness length permits padding and avoids a separator. -/
def NP : Set Bits :=
  {f | ∃ (q : Polynomial ℕ) (verify : Word → Bool),
    Poly (fun z => [verify z]) ∧
    ∀ x : Word, f (rank x) = true ↔
      ∃ c : Word, c.length = q.eval x.length ∧ verify (x ++ c) = true}

theorem P_subset_NP : P ⊆ NP := by
  intro f hf
  refine ⟨0, fun w => f (rank w), hf, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, by simpa using hx⟩
  · rintro ⟨c, hc, hv⟩
    have hc' : c = [] := List.length_eq_zero_iff.mp (by simpa using hc)
    simpa [hc'] using hv

end PNorm
end
