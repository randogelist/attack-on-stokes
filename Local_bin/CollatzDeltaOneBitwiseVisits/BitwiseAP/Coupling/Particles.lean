-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
module

public import Mathlib

/-!
# Simultaneous shortcut histories

A particle records the odd count and the value at the least lift of
the input cylinder. Its state as a function of the remaining lift z
is p.2 + 3^p.1 * z. One extra bit acts on every particle at once.
-/

@[expose] public section

namespace BitwiseAP.Fuse

open Finset

abbrev Pt := ℕ × ℕ

def short (x : ℕ) : ℕ := if x%2 = 0 then x/2 else (3*x+1)/2

def lift (p : Pt) (b : ℕ) : ℕ := p.2 + 3^p.1*b

def adv (b : ℕ) (p : Pt) : Pt := (p.1 + lift p b % 2, short (lift p b))

noncomputable def root (a : ℝ) (b : ℕ) : ℝ := (a+b)/2

noncomputable def v (a : ℝ) (p : Pt) : ℝ := (p.2 : ℝ) - 3^p.1*a

theorem adv_level (p : Pt) (b : ℕ) : (adv b p).1 = p.1 + lift p b % 2 := rfl

theorem adv_state (p : Pt) (b : ℕ) :
    2 * (adv b p).2 = 3^(lift p b % 2)*lift p b + lift p b%2 := by
  have hc : lift p b%2 = 0 ∨ lift p b%2 = 1 := by omega
  change 2 * short (lift p b) = _
  rcases hc with h|h
  · simp only [short,h,ite_true,pow_zero,one_mul,add_zero]
    omega
  · simp only [short,h,one_ne_zero,ite_false,pow_one]
    omega

theorem adv_complement (p : Pt) : lift p 0 % 2 + lift p 1 % 2 = 1 := by
  have h : 3^p.1%2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  simp only [lift,mul_zero,add_zero,mul_one]
  omega

end BitwiseAP.Fuse
end
