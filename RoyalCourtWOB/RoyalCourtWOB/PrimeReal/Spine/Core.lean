import RoyalCourtWOB.Spine.Basic

namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false

noncomputable def digit (A : Set ℕ) (n : ℕ) : ℚ := by
  classical
  exact if n ∈ A then 1 else 0

@[simp] theorem digit_mem {A : Set ℕ} {n : ℕ} (h : n ∈ A) : digit A n = 1 := by
  simp [digit, h]

@[simp] theorem digit_notMem {A : Set ℕ} {n : ℕ} (h : n ∉ A) : digit A n = 0 := by
  simp [digit, h]

noncomputable def vote (U : Family) (A : Set ℕ) : ℚ := by
  classical
  exact if U A then 1 else 0

def BinaryCode (z : Set ℕ → ℝ) : Prop :=
  ∀ A B C : Set ℕ, z A + z B = z C ↔ Disjoint A B ∧ A ∪ B = C

def Normalized (z : Set ℕ → ℝ) (f : ℝ → ℚ) : Prop :=
  f (z Set.univ) = 1 ∧ (∀ A, f (z A) = 0 ∨ f (z A) = 1) ∧
  ∀ x ∈ Set.range z, ∀ y ∈ Set.range z, x + y ∈ Set.range z → f (x+y) = f x + f y

def Decodes (z : Set ℕ → ℝ) (f : ℝ → ℚ) : Family := fun A => f (z A) = 1

end RoyalCourtWOB.PrimeReal
