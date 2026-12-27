import Mathlib
import CanonicalURH.Spine.Admission
import CanonicalURH.Spine.Orders
import CanonicalURH.Spine.Twists

/-! BX01, BX04 and BX05. Codes for the prescribed arithmetic objects,
their normalized right-hand germs, duals, phases and tags come from the
caller. The quantifiers for existence range over the original codes. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH
open Filter Topology LanglandsAssembly TheEndOfRH
open scoped Classical

inductive Sector where
  | zeta | finiteHecke | artin | cusp | isobaric | motive
  deriving DecidableEq

structure Registry (D : Type*) where
  sector : D → Sector
  germ : D → ℂ → ℂ
  dual : D → D
  dual_dual : Function.Involutive dual
  phase : D → ℂ
  unitary : ∀ d, ‖phase d‖ = 1
  compatible : ∀ d, phase d * phase (dual d) = 1

namespace Registry
variable {D : Type*} (R : Registry D)

/-- The finite local order condition excludes the zero germ at every point. -/
def Continues (d : D) (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f Set.univ ∧ (∀ z, meromorphicOrderAt f z ≠ ⊤) ∧
  ∃ b : ℝ, ∀ z : ℂ, b < z.re → f z = R.germ d z

/-- Compare punctured germs, so choices of values at poles are irrelevant. -/
def Comp (d : D) (f : ℂ → ℂ) : Prop :=
  R.Continues d f ∧ ∃ g : ℂ → ℂ, R.Continues (R.dual d) g ∧
    ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, f s = R.phase d * g (1-s)

def Completed := {x : D × (ℂ → ℂ) // R.Comp x.1 x.2}

def descriptor (j : R.Completed) : D := j.val.1

def Total : Prop := ∀ d, ∃ f, R.Comp d f

def MotiveTotal : Prop := ∀ d, R.sector d = .motive → ∃ f, R.Comp d f

def ClassicalTotal : Prop := ∀ d, R.sector d ≠ .motive → ∃ f, R.Comp d f

theorem total_iff : R.Total ↔ Function.Surjective R.descriptor := by
  constructor
  · intro h d
    obtain ⟨f,hf⟩ := h d
    exact ⟨⟨(d,f),hf⟩,rfl⟩
  · intro h d
    obtain ⟨j,rfl⟩ := h d
    exact ⟨j.val.2,j.property⟩

theorem total_split : R.Total ↔ R.ClassicalTotal ∧ R.MotiveTotal := by
  constructor
  · intro h
    exact ⟨fun d _ => h d, fun d _ => h d⟩
  · rintro ⟨hc,hm⟩ d
    by_cases h : R.sector d = .motive
    · exact hm d h
    · exact hc d h

def row (j : R.Completed) : OrderRow := fun z =>
  if 0 < z.re ∧ z.re < 1 then (meromorphicOrderAt j.val.2 z).untop₀ else 0

def marks (j : R.Completed) (z : ℂ) : Prop := 0 < R.row j z

theorem mark_iff (j : R.Completed) (z : ℂ) :
    R.marks j z ↔ (0 < z.re ∧ z.re < 1) ∧
      0 < (meromorphicOrderAt j.val.2 z).untop₀ := by
  by_cases h : 0 < z.re ∧ z.re < 1 <;> simp [marks, row, h]

def rows (k : Sector) : Set OrderRow :=
  {f | ∃ j : R.Completed, R.sector (R.descriptor j) = k ∧ R.row j = f}

def zeros (k : Sector) : Set ℂ := orderZeros (R.rows k)

def allMarks : Set ℂ := {z | ∃ j : R.Completed, R.marks j z}

def Arithmetic : Prop := BKQRHDualHB.FullURH (admission R.marks)
def CompleteURH : Prop := R.Total ∧ R.Arithmetic

theorem arithmetic_iff : R.Arithmetic ↔ Line R.allMarks := by
  rw [Arithmetic, full_singletons]
  constructor
  · rintro h z ⟨j,hj⟩
    exact h j z hj
  · intro h j z hj
    exact h z ⟨j,hj⟩

theorem zero_iff (k : Sector) (z : ℂ) :
    z ∈ R.zeros k ↔ ∃ j : R.Completed, R.sector (R.descriptor j) = k ∧ R.marks j z := by
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,hz⟩
    exact ⟨j,hj,hz⟩
  · rintro ⟨j,hj,hz⟩
    exact ⟨R.row j,⟨j,hj,rfl⟩,hz⟩

theorem all_sectors : R.allMarks =
    (R.zeros .zeta ∪ R.zeros .finiteHecke ∪ R.zeros .artin ∪ R.zeros .cusp ∪
      R.zeros .isobaric) ∪ R.zeros .motive := by
  ext z
  simp only [Set.mem_union, zero_iff]
  constructor
  · rintro ⟨j,hj⟩
    cases h : R.sector (R.descriptor j) with
    | zeta => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j,h,hj⟩))))
    | finiteHecke => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j,h,hj⟩))))
    | artin => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j,h,hj⟩)))
    | cusp => exact Or.inl (Or.inl (Or.inr ⟨j,h,hj⟩))
    | isobaric => exact Or.inl (Or.inr ⟨j,h,hj⟩)
    | motive => exact Or.inr ⟨j,h,hj⟩
  · rintro (((((⟨j,_,hj⟩ | ⟨j,_,hj⟩) | ⟨j,_,hj⟩) | ⟨j,_,hj⟩) | ⟨j,_,hj⟩) | ⟨j,_,hj⟩)
    all_goals exact ⟨j,hj⟩

def Inputs : Prop := SectorData (R.zeros .zeta) (R.zeros .finiteHecke)
  (R.zeros .artin) (R.zeros .cusp) (R.zeros .isobaric)

theorem reduce (s : R.Inputs) : R.allMarks = R.zeros .cusp ∪ R.zeros .motive := by
  rw [R.all_sectors, (sector_reduction s).2.2]

theorem arithmetic_split (s : R.Inputs) :
    R.Arithmetic ↔ Line (R.zeros .cusp) ∧ Line (R.zeros .motive ∖ R.zeros .cusp) := by
  rw [R.arithmetic_iff, R.reduce s, line_union_diff]

theorem complete_split (s : R.Inputs) (c : R.ClassicalTotal) :
    R.CompleteURH ↔ R.MotiveTotal ∧ Line (R.zeros .cusp) ∧
      Line (R.zeros .motive ∖ R.zeros .cusp) := by
  rw [CompleteURH, R.total_split, and_iff_right c, R.arithmetic_split s]

#print axioms total_iff
#print axioms mark_iff
#print axioms arithmetic_split
#print axioms complete_split
end Registry
end CanonicalURH
end
