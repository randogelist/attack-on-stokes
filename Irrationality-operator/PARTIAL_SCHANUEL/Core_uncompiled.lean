import FDSP2_HYPERTRANSCENDENCE.main

/-!
PARTIAL_SCHANUEL core definitions and the FDSP₂ branch-subfamily extraction.

Prepared source only. This module has not been compiled. It deliberately
imports the existing FDSP₂ source without changing its declarations.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The logarithmic branch shift for a fixed positive real rho. -/
def branchShift (rho : ℝ) (k : ℕ) : ℂ :=
  (↑(rho * Real.log rho) : ℂ) +
    (↑(2 * Real.pi * rho * (k : ℝ)) : ℂ) * Complex.I

/-- The branch shifts are pairwise distinct whenever rho is positive. -/
theorem branchShift_injective {rho : ℝ} (hrho : 0 < rho) :
    Function.Injective (branchShift rho) := by
  intro i j hij
  have him := congrArg Complex.im hij
  have hmul :
      (2 * Real.pi * rho) * (i : ℝ) =
        (2 * Real.pi * rho) * (j : ℝ) := by
    simpa [branchShift, mul_assoc, mul_left_comm, mul_comm] using him
  have hscale : 2 * Real.pi * rho ≠ 0 := by positivity
  have hreal : (i : ℝ) = (j : ℝ) :=
    mul_left_cancel₀ hscale hmul
  exact_mod_cast hreal

/-- The FDSP₂ zero-order jet at the kth logarithmic branch. -/
def branchJet (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) : Jet :=
  { h := branchShift rho k
    t := lambda
    ht := hlambda
    m := 0
    l := 0 }

/-- The branch jet labels are pairwise distinct. -/
theorem branchJet_injective {rho lambda : ℝ}
    (hrho : 0 < rho) (hlambda : 0 < lambda) :
    Function.Injective (branchJet rho lambda hlambda) := by
  intro i j hij
  apply branchShift_injective hrho
  exact congrArg Jet.h hij

/-- The analytic representative associated with a branch label. -/
def branchFunction (b : ℕ) (c : FrontdoorCode b (0 : ℝ))
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) : ℂ → ℂ :=
  jetValue untwisted (weightFunction b c.val)
    (branchJet rho lambda hlambda k)

/-- Its right-half-plane germ. -/
def branchGerm (b : ℕ) (c : FrontdoorCode b (0 : ℝ))
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) : RightGerm :=
  germ (branchFunction b c rho lambda hlambda k)

/-- The exponential observation, represented as a right-half-plane germ. -/
def branchExpGerm (b : ℕ) (c : FrontdoorCode b (0 : ℝ))
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) : RightGerm :=
  germ (fun s => Complex.exp (branchFunction b c rho lambda hlambda k s))

/-- The two observation types: the FDSP value and its exponential. -/
def branchObservationGerm (b : ℕ) (c : FrontdoorCode b (0 : ℝ))
    (rho lambda : ℝ) (hlambda : 0 < lambda) : Nat ⊕ Nat → RightGerm
  | Sum.inl k => branchGerm b c rho lambda hlambda k
  | Sum.inr k => branchExpGerm b c rho lambda hlambda k

/-- The finite observation coordinates associated with a finite branch set. -/
def branchSupport (I : Finset ℕ) : Finset (Nat ⊕ Nat) :=
  I.image Sum.inl ∪ I.image Sum.inr

/-- Numerical observations at a common specialization point. -/
def branchNumericalObservation (b : ℕ) (c : FrontdoorCode b (0 : ℝ))
    (rho lambda : ℝ) (hlambda : 0 < lambda) (s₀ : ℂ) :
    Nat ⊕ Nat → ℂ
  | Sum.inl k => branchFunction b c rho lambda hlambda k s₀
  | Sum.inr k => Complex.exp (branchFunction b c rho lambda hlambda k s₀)

/-- The FDSP₂ theorem supplies algebraic independence of every finite
zero-order branch family. This is the exact subfamily extraction; it does
not yet include exponentials or numerical specialization. -/
theorem branchGerms_independent
    (b : ℕ) (c : FrontdoorCode b (0 : ℝ)) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda) :
    AlgebraicIndependent ℂ
      (branchGerm b c rho lambda hlambda) := by
  have hfamily := family_independent untwisted hb c.property
  have hinj : Function.Injective
      (fun k : ℕ => Sum.inl (branchJet rho lambda hlambda k) :
        Generator) := by
    intro i j hij
    apply branchJet_injective hrho hlambda
    exact congrArg Sum.inl hij |> fun h => by
      injection h with h'
      exact h'
  have hsub := hfamily.comp
    (fun k : ℕ => Sum.inl (branchJet rho lambda hlambda k)) hinj
  simpa [branchGerm, branchFunction, family, jetGerm] using hsub

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end
