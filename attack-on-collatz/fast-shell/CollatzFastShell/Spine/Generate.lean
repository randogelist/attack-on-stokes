import CollatzFastShell.Spine.Defs

/-! No real arithmetic or residue table is needed by these generators. -/
namespace CollatzFastShell
set_option autoImplicit false

def spare (N : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | f+1 => fun x => if N ≤ 2*x then 0 else spare N f (2*x) + 1

def emitEE (child : ℕ → ℕ → Finset ℕ) (N x d : ℕ) : Finset ℕ :=
  if N ≤ 4*x then {2*x} else child (4*x) (min 32 (d+4))

def emit (N : ℕ) : ℕ → ℕ → ℕ → Finset ℕ
  | 0 => fun _ _ => ∅
  | f+1 => fun x d =>
    let b := spare N 8 x
    if b = 0 ∨ d+2*b ≤ 14 then {2^b*x}
    else
      let onEven := emitEE (emit N f) N x d
      if x%9 = 2 ∧ 1 ≤ d then onEven ∪ emit N f ((4*x-2)/3) (d-1)
      else if x%9 = 8 ∧ 3 ≤ d then onEven ∪ emit N f ((2*x-1)/3) (d-3)
      else onEven

def starts (N : ℕ) : Finset ℕ :=
  if N ≤ 16 then {2 ^ spare N 8 1} else emit N N 8 16

def twice : ℕ ↪ ℕ := ⟨fun n => 2*n, by intro x y he; change 2*x = 2*y at he; omega⟩

def strictStarts (N : ℕ) : Finset ℕ :=
  if N = 2 then {1} else (starts ((N+1)/2)).map twice

end CollatzFastShell
