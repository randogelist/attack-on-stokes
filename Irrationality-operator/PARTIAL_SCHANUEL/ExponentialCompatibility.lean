import PARTIAL_SCHANUEL.DifferentialField_uncompiled
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Set Topology

noncomputable section

namespace MeromorphicOn.FunctionRing

variable {U : Set ℂ} [Fact (IsConnected U)] [(codiscreteWithin U).NeBot]

local notation "K" => MeromorphicOn.functionRing ℂ ℂ U
local notation "G" => Germ (codiscreteWithin U) ℂ

theorem exponential_derivative_germ (f : ℂ → ℂ)
    (hf : MeromorphicOn f U)
    (he : MeromorphicOn (fun z => Complex.exp (f z)) U) :
    meromorphicDeriv
      (⟨((fun z => Complex.exp (f z)) : G),
        MeromorphicOn.coe_mem_functionRing he⟩ : K) =
      (⟨((fun z => Complex.exp (f z)) : G),
        MeromorphicOn.coe_mem_functionRing he⟩ : K) *
      meromorphicDeriv (⟨(f : G), MeromorphicOn.coe_mem_functionRing hf⟩ : K) := by
  apply Subtype.ext
  change (meromorphicDeriv _).1 = ((fun z => Complex.exp (f z)) : G) *
    (meromorphicDeriv _).1
  rw [meromorphicDeriv_ofFun (fun z => Complex.exp (f z)) he,
      meromorphicDeriv_ofFun f hf]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.analyticAt_mem_codiscreteWithin] with z hz
  exact ((Complex.hasDerivAt_exp (f z)).comp z
    hz.differentiableAt.hasDerivAt).deriv

/-- Exponential observations are nonzero in the meromorphic field. -/
theorem exponential_germ_ne_zero (f : ℂ → ℂ)
    (he : MeromorphicOn (fun z => Complex.exp (f z)) U) :
    (⟨((fun z => Complex.exp (f z)) : G),
      MeromorphicOn.coe_mem_functionRing he⟩ : K) ≠ 0 := by
  intro h
  have hg : ((fun z => Complex.exp (f z)) : G) = 0 :=
    congrArg Subtype.val h
  have hev : (fun z => Complex.exp (f z)) =ᶠ[codiscreteWithin U]
      (0 : ℂ → ℂ) := Germ.coe_eq.mp hg
  obtain ⟨z, hz⟩ := hev.exists
  exact Complex.exp_ne_zero (f z) hz

end MeromorphicOn.FunctionRing
