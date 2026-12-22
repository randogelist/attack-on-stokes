import URHStrong.Spine.Arithmetic
import URHConditional.main

/-!
R is fixed independently. Each marked object has a finite list of factors
and vertical shifts, chosen before the mark. The row estimate and genuine
coverage still have to be established for the intended application.
-/

set_option autoImplicit false
noncomputable section

namespace URHStrong
open LanglandsAssembly TheEndOfRH

structure Row where
  code : URHConditional.Code
  G : ℂ → ℂ

def rightDomain : Set ℂ := {s | (1 : ℝ) / 2 < s.re}

def Regular (r : Row) : Prop :=
  DifferentiableOn ℂ r.G rightDomain ∧
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 4 ≤ s.re →
    r.G s ≠ 0 ∧ ‖deriv r.G s / r.G s‖ ≤ C

def node (i : ℕ) : ℂ := 6 + (i : ℂ)

def exactSample (r : Row) (b i : ℕ) : ℝ :=
  (b : ℝ) * (URHConditional.harmonic (6+i) : ℝ) +
    (deriv r.G (node i) / r.G (node i)).re

def ExactBlocks (r : Row) : Prop :=
  ∀ k N : ℕ, 1 ≤ k → ∃ d b : ℕ, max 2 N ≤ d ∧ (1+b)^k ≤ d ∧
    ∀ v : Fin d → ℝ,
      0 ≤ URHConditional.quad (URHConditional.kernel (exactSample r b)) d v

def reflected (z : ℂ) : ℂ :=
  ⟨max z.re (1 - z.re), z.im⟩

def FactorCover (R : Set Row) (U : UniversalCompletedLFamily) : Prop :=
  ∀ X : U.Object, ∃ L : List (Row × ℝ),
    (∀ p ∈ L, p.1 ∈ R) ∧ ∀ z : ℂ, U.nontrivialZero X z →
      ∃ p ∈ L, p.1.G (reflected z + (p.2 : ℂ) * Complex.I) = 0

/-- This is the analytical endpoint. Regular requires nonvanishing only on Re s ≥ 4. -/
def PartB (R : Set Row) (U : UniversalCompletedLFamily) : Prop :=
  FactorCover R U ∧ ∀ r ∈ R, Regular r ∧ ExactBlocks r

def Accurate (r : Row) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ m : ℕ, N ≤ m → ∀ b i : ℕ, i < m →
    |(URHConditional.sample (atBias r.code b) m i : ℝ) - exactSample r b i| *
      (m : ℝ)^3 ≤ C

def Late (test : ℕ → ℕ → Prop) : Prop :=
  ∀ k M : ℕ, 1 ≤ k → ∃ m b : ℕ, max 2 M ≤ m ∧
    (1+b)^k ≤ 1 + Nat.log 2 m ∧ test m b

def SmallPass (r : Row) : Prop :=
  Late (fun m b => URHConditional.Pass (atBias r.code b) m)

def Realization (R : Set Row) (U : UniversalCompletedLFamily) : Prop :=
  FactorCover R U ∧ ∀ r ∈ R, Regular r ∧ Accurate r

def SmallCertificates (R : Set Row) : Prop :=
  ∀ r ∈ R, Late (Certificate r.code)

theorem pass_from_late (hA : PartA) (r : Row)
    (h : Late (Certificate r.code)) : SmallPass r := by
  intro k M hk
  obtain ⟨m, b, hm, hb, cert⟩ := h k M hk
  exact ⟨m, b, hm, hb, pass_of_certificate hA (by omega) cert⟩

theorem right_of_off (z : ℂ) (t : ℝ) (off : z.re ≠ (1 : ℝ) / 2) :
    reflected z + (t : ℂ) * Complex.I ∈ rightDomain := by
  change (1 : ℝ) / 2 < (reflected z + (t : ℂ) * Complex.I).re
  have shift : (reflected z + (t : ℂ) * Complex.I).re = (reflected z).re := by
    simp [Complex.mul_re]
  rw [shift]
  change (1 : ℝ) / 2 < max z.re (1 - z.re)
  rcases lt_or_gt_of_ne off with lo | hi
  · exact lt_of_lt_of_le (by linarith only [lo]) (le_max_right z.re (1 - z.re))
  · exact lt_of_lt_of_le hi (le_max_left _ _)

end URHStrong
end
