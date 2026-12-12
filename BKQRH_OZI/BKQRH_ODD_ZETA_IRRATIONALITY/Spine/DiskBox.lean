import Mathlib

/-!
Integer arithmetic for enclosing the rational expressions in the disk tests.
Each coordinate and each radius is measured in units of 10⁻⁴⁰.
-/

noncomputable section
namespace BKQ

def boxScale : ℤ := 10^40

structure DBox where
  x : ℤ
  y : ℤ
  r : ℤ

def DBox.val (u : DBox) : ℂ := (u.x : ℂ) + (u.y : ℂ) * Complex.I

def DBox.Covers (u : DBox) (z : ℂ) : Prop :=
  ‖(boxScale : ℂ) * z - u.val‖ ≤ (u.r : ℝ)

def DBox.size (u : DBox) : ℤ := |u.x| + |u.y|

def DBox.rat (a b d : ℤ) : DBox :=
  ⟨a * boxScale / d, b * boxScale / d, 2⟩

def DBox.add (u v : DBox) : DBox := ⟨u.x + v.x, u.y + v.y, u.r + v.r⟩

def DBox.neg (u : DBox) : DBox := ⟨-u.x, -u.y, u.r⟩

def DBox.mul (u v : DBox) : DBox :=
  ⟨(u.x * v.x - u.y * v.y) / boxScale, (u.x * v.y + u.y * v.x) / boxScale,
    (u.size * v.r + v.size * u.r + u.r * v.r) / boxScale + 3⟩

def DBox.one : DBox := ⟨boxScale, 0, 0⟩

def DBox.zero : DBox := ⟨0, 0, 0⟩

def DBox.pow (u : DBox) : ℕ → DBox
  | 0 => DBox.one
  | n+1 => (u.pow n).mul u

def DBox.sum (f : ℕ → DBox) : ℕ → DBox
  | 0 => DBox.zero
  | n+1 => (DBox.sum f n).add (f n)

def DBox.small (u : DBox) : Bool :=
  decide ((u.size + u.r) * 2000000 ≤ boxScale)

end BKQ
end
