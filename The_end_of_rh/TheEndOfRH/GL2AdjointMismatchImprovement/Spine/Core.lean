import Mathlib

/-! Common definitions and BX01. All empirical averages act on the same row space. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open Filter
open scoped Topology Classical

def avg (x y : ℝ) : ℝ := (x+y)/2
def prod (x y : ℝ) : ℝ := x*y
def gap (x y : ℝ) : ℝ := (avg x y)^2 - prod x y
def mismatch (x y : ℝ) : ℝ := if x = y then 0 else 1
def greater (x y : ℝ) : ℝ := if y < x then 1 else 0
def bound : ℝ := 2721591310958 / 10000000000000
def adj (x : ℝ) : ℝ := x - 1
def fourth (x : ℝ) : ℝ := x^2 - 3*x + 1

theorem bound_pos : 0 < bound := by norm_num [bound]
theorem gain : (2:ℝ)/9 < (549:ℝ)/2018 ∧ (549:ℝ)/2018 < bound ∧ bound < 2/5 := by
  norm_num [bound]

theorem gap_identity (x y : ℝ) : gap x y = (x-y)^2/4 := by
  unfold gap avg prod
  ring

/-- AX01 supplies the unramified roots and their unitary trace identity. -/
theorem satake_ratio (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : star (u+v) = u⁻¹ + v⁻¹) :
    (↑(‖u+v‖^2 : ℝ) : ℂ) = 2 + u/v + v/u := by
  have hh : (↑(‖u+v‖^2 : ℝ) : ℂ) = (u+v) * star (u+v) := by
    simpa only [Complex.ofReal_pow, starRingEnd_apply] using (Complex.mul_conj' (u+v)).symm
  rw [hh, h]
  field_simp <;> ring

/-- At exponent r the two ratios w,z are inverse to each other.
At exponent 2r they become w²,z². -/
theorem BX01 (w z : ℂ) (x x₂ : ℝ) (hw : w*z = 1)
    (hx : (x : ℂ) = 2 + w + z) (h₂ : (x₂ : ℂ) = 2 + w^2 + z^2) :
    (adj x : ℂ) = w + 1 + z ∧
    (fourth x : ℂ) = w^2 + w + 1 + z + z^2 ∧ x₂ = (x - 2)^2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold adj
    push_cast
    rw [hx]
    ring
  · unfold fourth
    push_cast
    rw [hx]
    linear_combination 2 * hw
  · apply Complex.ofReal_injective
    push_cast
    rw [hx, h₂]
    linear_combination -2 * hw

inductive Label where
  | one | u | v | w | z
  deriving DecidableEq

variable {ι : Type*}

def row (x y : ι → ℝ) : Label → ι → ℝ
  | .one => fun _ => 1
  | .u => fun i => adj (x i)
  | .v => fun i => adj (y i)
  | .w => fun i => fourth (x i)
  | .z => fun i => fourth (y i)

def coincide (sameFourth : Prop) (i j : Label) : Prop :=
  i = j ∨ (sameFourth ∧ ((i = .w ∧ j = .z) ∨ (i = .z ∧ j = .w)))

def target (s : Prop) (i j : Label) : ℝ :=
  if coincide s i j then 1 else 0

def GramAt (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) (x y : ι → ℝ) (s : Prop) : Prop :=
  ∀ i j : Label, Tendsto (fun X => M X (fun a => row x y i a * row x y j a))
    atTop (𝓝 (target s i j))

/-- The selected Satake data. Equality of fourth lifts refers to both
powers, independently of any limiting average. -/
structure TraceLaws (x y : ι → ℝ) (s : Prop) : Prop where
  left : ∀ i, 0 ≤ x i
  right : ∀ i, 0 ≤ y i
  equal : s → ∀ i, fourth (x i) = fourth (y i)
  double : s → ∀ i, ∃ j, x j = (x i - 2)^2 ∧ y j = (y i - 2)^2

def InUnit (f : ι → ℝ) : Prop := ∀ i, 0 ≤ f i ∧ f i ≤ 1

theorem mismatch_unit (x y : ι → ℝ) : InUnit (fun i => mismatch (x i) (y i)) := by
  intro i
  by_cases h : x i = y i <;> simp [mismatch, h]

theorem greater_unit (x y : ι → ℝ) : InUnit (fun i => greater (x i) (y i)) := by
  intro i
  by_cases h : y i < x i <;> simp [greater, h]

end GL2Improvement
end
