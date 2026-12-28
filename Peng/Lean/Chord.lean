import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Generic one-sided interpolation error and hierarchical real-interval certificates.
The derivative hypotheses apply only to open intervals between the knots. No
smoothness across a knot is required.
-/
noncomputable section
namespace Peng.Chord
open Set

/-- An upper bound for the second derivative on the open part of one cell.
The two derivative functions can be supplied in closed form. -/
structure Curvature (f : ℝ → ℝ) (l r B : ℝ) : Prop where
  nonneg : 0 ≤ B
  cont : ContinuousOn f (Icc l r)
  estimates : ∃ f' f'' : ℝ → ℝ, (∀ t ∈ Ioo l r, HasDerivAt f (f' t) t) ∧
    (∀ t ∈ Ioo l r, HasDerivAt f' (f'' t) t) ∧ (∀ t ∈ Ioo l r, f'' t ≤ B)

variable {f : ℝ → ℝ} {l r B : ℝ}

theorem Curvature.of_deriv (hb : 0 ≤ B) (hc : ContinuousOn f (Icc l r))
    (h₁ : ∀ t ∈ Ioo l r, DifferentiableAt ℝ f t)
    (h₂ : ∀ t ∈ Ioo l r, DifferentiableAt ℝ (deriv f) t)
    (h₃ : ∀ t ∈ Ioo l r, deriv (deriv f) t ≤ B) :
    Curvature f l r B :=
  ⟨hb, hc, deriv f, deriv (deriv f), fun t ht => (h₁ t ht).hasDerivAt,
    fun t ht => (h₂ t ht).hasDerivAt, h₃⟩

/-- Subtracting a quadratic centered on the midpoint makes the function concave. -/
theorem Curvature.concave (h : Curvature f l r B) :
    ConcaveOn ℝ (Icc l r) (fun x => f x - B / 2 * (x - (l+r)/2)^2) := by
  obtain ⟨f', f'', h₁, h₂, h₃⟩ := h.estimates
  refine concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun t => f' t - B * (t - (l+r)/2)) (f'' := fun t => f'' t - B)
    (convex_Icc l r) ?_ ?_ ?_ ?_
  · exact h.cont.sub (continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2)).continuousOn
  · rw [interior_Icc]
    intro t ht
    have dd := ((((hasDerivAt_id' t).sub_const ((l+r)/2)).pow 2).const_mul (B/2))
    apply HasDerivAt.hasDerivWithinAt
    convert (h₁ t ht).sub dd using 1 <;> first | rfl | ring
  · rw [interior_Icc]
    intro t ht
    have dd := (((hasDerivAt_id' t).sub_const ((l+r)/2)).const_mul B)
    apply HasDerivAt.hasDerivWithinAt
    convert (h₂ t ht).sub dd using 1 <;> first | rfl | ring
  · rw [interior_Icc]
    exact fun t ht => sub_nonpos.mpr (h₃ t ht)

theorem concave_min {g : ℝ → ℝ} (h : ConcaveOn ℝ (Icc l r) g)
    {x : ℝ} (hx : x ∈ Icc l r) : min (g l) (g r) ≤ g x := by
  obtain ⟨hl, hr⟩ := hx
  rcases (hl.trans hr).eq_or_lt with he|hlt
  · have := le_antisymm hl (hr.trans he.ge)
    rw [← this]
    exact min_le_left _ _
  have hpos := sub_pos.mpr hlt
  let a := (r-x)/(r-l)
  let b := (x-l)/(r-l)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr) hpos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) hpos.le
  have hu : a + b = 1 := by unfold a b; field_simp; ring
  have he : a*l + b*r = x := by unfold a b; field_simp; ring
  have hch := h.2 (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) ha hb hu
  simp only [smul_eq_mul,he] at hch
  calc
    _ = a * min (g l) (g r) + b * min (g l) (g r) := by rw [← add_mul, hu, one_mul]
    _ ≤ a * g l + b * g r := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    _ ≤ _ := hch

/-- The factor 1/8 also works for a single point. -/
theorem chord (h : Curvature f l r B) {x : ℝ} (hx : x ∈ Icc l r) :
    min (f l) (f r) - B * (r-l)^2 / 8 ≤ f x := by
  have hm := concave_min h.concave hx
  have hl : B/2 * (l - (l+r)/2)^2 = B*(r-l)^2/8 := by ring
  have hr : B/2 * (r - (l+r)/2)^2 = B*(r-l)^2/8 := by ring
  rw [hl,hr] at hm
  refine le_trans (le_trans (le_min ?_ ?_) hm) (sub_le_self _
    (mul_nonneg (div_nonneg h.nonneg (by norm_num)) (sq_nonneg _)))
  · exact sub_le_sub (min_le_left _ _) le_rfl
  · exact sub_le_sub (min_le_right _ _) le_rfl

/-- Endpoint data suffice once the curvature error is bounded on the cell. -/
theorem positive_of_endpoints (h : Curvature f l r B) {p : ℝ}
    (hp : B * (r-l)^2 / 8 ≤ p) (hl : p < f l) (hr : p < f r)
    {x : ℝ} (hx : x ∈ Icc l r) : 0 < f x := by
  exact lt_of_lt_of_le (sub_pos.mpr (lt_of_le_of_lt hp (lt_min hl hr))) (chord h hx)

/-- An inductive cover records a finite subdivision, either uniform or adaptive.
The join is included by both children. -/
inductive Cover (P : ℝ → ℝ → Prop) : ℝ → ℝ → Prop where
  | leaf {a b : ℝ} (h : P a b) : Cover P a b
  | split {a m b : ℝ} (left : Cover P a m) (right : Cover P m b) : Cover P a b

variable {P : ℝ → ℝ → Prop}

theorem Cover.on_interval {Q : ℝ → Prop} (pieces : Cover P l r)
    (test : ∀ a b, P a b → ∀ x ∈ Icc a b, Q x) : ∀ x ∈ Icc l r, Q x := by
  induction pieces with
  | leaf h => exact test _ _ h
  | @split a m b left right ih jh =>
    intro x hx
    rcases le_total x m with h|h
    · exact ih x ⟨hx.1,h⟩
    · exact jh x ⟨h,hx.2⟩

/-- A table with at least two knots can be used without constructing a tree.
Each gap can itself have optional refinements. -/
theorem Cover.of_knots (t : ℕ → ℝ) (n : ℕ)
    (h : ∀ i ≤ n, Cover P (t i) (t (i+1))) : Cover P (t 0) (t (n+1)) := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact .split (ih fun i hi => h i (Nat.le_succ_of_le hi)) (h (n+1) le_rfl)

/-- A terminal amplitude interval requires a derivative estimate and only
two endpoint value comparisons. -/
def Samples (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ M : ℝ, Curvature f a b M ∧
    M * (b-a)^2 / 8 < f a ∧ M * (b-a)^2 / 8 < f b

theorem Samples.positive (h : Samples f l r) : ∀ x ∈ Icc l r, 0 < f x := by
  obtain ⟨_,hc,hl,hr⟩ := h
  exact fun _ hx => positive_of_endpoints hc le_rfl hl hr hx

theorem positive_on_cover (h : Cover (Samples f) l r) : ∀ x ∈ Icc l r, 0 < f x :=
  h.on_interval (Q := fun x => 0 < f x) fun _ _ hcell => hcell.positive

end Peng.Chord
