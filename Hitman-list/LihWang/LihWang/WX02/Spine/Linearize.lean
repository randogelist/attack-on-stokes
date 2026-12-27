import LihWang.WX02.Spine.Exchange

/-! Linearize every generator in §42.3. Repeated edges and repeated
terms are retained. The value of the resulting integer linear form
at the sampled word averages is exactly the generator average. -/

noncomputable section
namespace LihWang.WX02.SixReplay
open Finset
abbrev Form := List (ℤ × List ℕ)
abbrev WordValues := List ℕ → ℝ

def assess (L : WordValues) (f : Form) : ℝ :=
  (f.map fun t => (t.1 : ℝ) * L t.2).sum

theorem assess_cons (L : WordValues) (a : ℤ × List ℕ) (g : Form) :
    assess L (a :: g) = (a.1 : ℝ) * L a.2 + assess L g := by
  simp [assess]

def translate (a : ℤ × List ℕ) (g : Form) : Form :=
  g.map (fun b => (a.1*b.1,a.2 ++ b.2))

def times : Form → Form → Form
  | [], _ => []
  | a::f, g => translate a g ++ times f g

def factors : List ℕ → Form
  | [] => [(1,[])]
  | a::f => times [(1,[]),(1,[a])] (factors f)

def expanded (g : Generator) : Form :=
  times (factors g.1) (times g.2 g.2)

private theorem monomial_append (x : ℕ → ℝ) (u v : List ℕ) :
    monomial (u++v) x = monomial u x * monomial v x := by
  simp [monomial]

def point (x : ℕ → ℝ) : WordValues := fun e => monomial e x

theorem assess_translate (x : ℕ → ℝ) (a : ℤ × List ℕ) (g : Form) :
    assess (point x) (translate a g) =
      (a.1 : ℝ) * monomial a.2 x * assess (point x) g := by
  induction g with
  | nil => simp [assess, translate]
  | cons b g ih =>
    rw [show translate a (b::g) = (a.1*b.1,a.2 ++ b.2) :: translate a g by rfl,
      assess_cons, assess_cons (point x) b g]
    change (((a.1*b.1 : ℤ) : ℝ) * monomial (a.2 ++ b.2) x +
      assess (point x) (translate a g)) =
      (a.1 : ℝ) * monomial a.2 x * ((b.1 : ℝ) * monomial b.2 x + assess (point x) g)
    rw [Int.cast_mul, monomial_append, ih]
    ring

private theorem assess_add (L : WordValues) (f g : Form) :
    assess L (f++g) = assess L f + assess L g := by
  simp [assess]

theorem assess_times (x : ℕ → ℝ) (f g : Form) :
    assess (point x) (times f g) = assess (point x) f * assess (point x) g := by
  induction f with
  | nil => simp [times, assess]
  | cons a f ih =>
    rw [times, assess_add, assess_translate, ih, assess_cons]
    change _ = ((a.1 : ℝ)*monomial a.2 x + assess (point x) f) * assess (point x) g
    ring

theorem assess_factors (x : ℕ → ℝ) (e : List ℕ) :
    assess (point x) (factors e) = monomial e (fun j => 1+x j) := by
  induction e with
  | nil => simp [factors, assess, point, monomial]
  | cons a e ih =>
    rw [factors, assess_times, ih]
    simp [assess, point, monomial]

theorem assess_expanded (x : ℕ → ℝ) (g : Generator) :
    assess (point x) (expanded g) = value g x := by
  rw [expanded, assess_times, assess_times, assess_factors, value, sq] <;> rfl

variable {n : ℕ}
theorem assess_sample (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (q : ℕ) (f : Form) :
    assess (word A R q) f = average A R q (fun x => assess (point x) f) := by
  induction f with
  | nil => simp [assess, average]
  | cons a f ih =>
    simp only [assess_cons]
    change (a.1 : ℝ) * word A R q a.2 + assess (word A R q) f =
      average A R q (fun x => (a.1 : ℝ) * monomial a.2 x + assess (point x) f)
    rw [ih]
    unfold word average
    rw [sum_add_distrib, ← mul_sum]
    ring

theorem generator_form (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (q : ℕ) (g : Generator) :
    assess (word A R q) (expanded g) = average A R q (value g) := by
  rw [assess_sample]
  exact congrArg (average A R q) (funext fun x => assess_expanded x g)

end LihWang.WX02.SixReplay
end
