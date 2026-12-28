import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Real polynomial tests in finitely many coordinates. The index type may be
infinite. Every expression reads only the finitely many coordinates it names.
The product rule defines a directional derivative without a norm on the
ambient function space.
-/

noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology

namespace T3Liouville

inductive Poly (I : Type) where
  | scalar (r : ℝ)
  | coord (i : I)
  | add (p q : Poly I)
  | mul (p q : Poly I)

namespace Poly

variable {I : Type}

/-- Lower bound on monomial degree in the displayed expression. Any
polynomial with zero jets through degree three can be written as a sum
of monomials of degree at least four, with zero represented by a zero
multiple of a quartic when a coordinate is available. -/
def order : Poly I → ℕ
  | .scalar _ => 0
  | .coord _ => 1
  | .add p q => min (order p) (order q)
  | .mul p q => order p + order q

def eval (p : Poly I) (x : I → ℝ) : ℝ :=
  match p with
  | .scalar r => r
  | .coord i => x i
  | .add a b => eval a x + eval b x
  | .mul a b => eval a x * eval b x

def diff (p : Poly I) (x v : I → ℝ) : ℝ :=
  match p with
  | .scalar _ => 0
  | .coord i => v i
  | .add a b => diff a x v + diff b x v
  | .mul a b => diff a x v * b.eval x + a.eval x * diff b x v

theorem eval_zero (p : Poly I) (hp : 0 < p.order) : p.eval 0 = 0 := by
  induction p with
  | scalar c => exact (lt_irrefl (0 : ℕ) hp).elim
  | coord i => rfl
  | add a b ha hb =>
    change 0 < min a.order b.order at hp
    change a.eval 0 + b.eval 0 = 0
    rw [ha (lt_of_lt_of_le hp (min_le_left _ _)),
      hb (lt_of_lt_of_le hp (min_le_right _ _)), add_zero]
  | mul a b ha hb =>
    change 0 < a.order + b.order at hp
    change a.eval 0 * b.eval 0 = 0
    by_cases h : a.order = 0
    · rw [h, zero_add] at hp
      rw [hb hp, mul_zero]
    · rw [ha (Nat.pos_of_ne_zero h), zero_mul]

theorem diff_zero (p : Poly I) (x : I → ℝ) : p.diff x 0 = 0 := by
  induction p with
  | scalar c => rfl
  | coord i => rfl
  | add a b ha hb =>
    change a.diff x 0 + b.diff x 0 = 0
    rw [ha, hb, add_zero]
  | mul a b ha hb =>
    change a.diff x 0 * b.eval x + a.eval x * b.diff x 0 = 0
    rw [ha, hb, zero_mul, mul_zero, add_zero]

def scale (p : Poly I) (c : ℝ) : Poly I := mul (scalar c) p

@[simp] theorem order_scale (p : Poly I) (c : ℝ) :
    (p.scale c).order = p.order := by
  change 0 + p.order = p.order
  exact zero_add _

@[simp] theorem eval_scale (p : Poly I) (c : ℝ) (x : I → ℝ) :
    (p.scale c).eval x = c * p.eval x := rfl

@[simp] theorem diff_scale (p : Poly I) (c : ℝ) (x v : I → ℝ) :
    (p.scale c).diff x v = c * p.diff x v := by
  change 0 * p.eval x + c * p.diff x v = c * p.diff x v
  rw [zero_mul, zero_add]

theorem eval_tendsto (p : Poly I) {α : Type*} {l : Filter α}
    {u : α → I → ℝ} {x : I → ℝ}
    (h : ∀ i, Tendsto (fun s => u s i) l (𝓝 (x i))) :
    Tendsto (fun s => p.eval (u s)) l (𝓝 (p.eval x)) := by
  induction p with
  | scalar c => exact tendsto_const_nhds
  | coord i => exact h i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

theorem chain (p : Poly I) {u : ℝ → I → ℝ} {v : I → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => u s i) (v i) t) :
    HasDerivAt (fun s => p.eval (u s)) (p.diff (u t) v) t := by
  induction p with
  | scalar c =>
    change HasDerivAt (fun _ : ℝ => c) 0 t
    exact hasDerivAt_const _ _
  | coord i => exact h i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

end Poly
end T3Liouville
end
