import Spine.PAP687.RestrictedRamanujanGram

/-!
PAP-687 prelean: exact quadratic-form decomposition of the
restricted Ramanujan Gram into full-box main plus CRT discrepancy.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {B : Type*} [Fintype B]

/-- Quadratic form of a real kernel on complex coefficients. -/
def realKernelQuadratic
    (K : B → B → ℝ) (v : B → ℂ) : ℂ :=
  ∑ b : B, ∑ b' : B,
    (K b b' : ℂ) * v b' * star (v b)

/-- Quadratic form of the actual restricted Ramanujan Gram. -/
def restrictedGramQuadratic
    (packet : B → ℤ → ℝ) (S : Finset ℤ) (v : B → ℂ) : ℂ :=
  realKernelQuadratic (restrictedRamanujanGram packet S) v

/-- Quadratic form of the full-box main Gram. -/
def fullBoxQuadratic
    (N : ℕ) (K : B → B → ℝ) (v : B → ℂ) : ℂ :=
  realKernelQuadratic (fullBoxMainGram N K) v

/-- Quadratic form of the rough CRT discrepancy. -/
def roughDiscrepancyQuadratic
    (packet : B → ℤ → ℝ) (S : Finset ℤ)
    (N : ℕ) (K : B → B → ℝ) (v : B → ℂ) : ℂ :=
  realKernelQuadratic (roughCRTDiscrepancy packet S N K) v

/-- Exact D185 quadratic split, with no estimate yet. -/
theorem restrictedGram_quadratic_split
    (packet : B → ℤ → ℝ) (S : Finset ℤ)
    (N : ℕ) (K : B → B → ℝ) (v : B → ℂ) :
    restrictedGramQuadratic packet S v =
      fullBoxQuadratic N K v +
        roughDiscrepancyQuadratic packet S N K v := by
  classical
  unfold restrictedGramQuadratic fullBoxQuadratic
    roughDiscrepancyQuadratic realKernelQuadratic
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro b' hb'
  rw [restrictedGram_eq_main_add_discrepancy]
  push_cast
  ring

end Erdos687Jacobs.Spine.PAP687
