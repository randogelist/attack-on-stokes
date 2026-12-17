import Mathlib.Analysis.Complex.Basic
import PARTIAL_SCHANUEL.MeromorphicFunctionField
import Mathlib.RingTheory.Derivation.Basic

/-!
# Differential structure on the meromorphic function field

PS-B1.1 continuation: descend pointwise complex differentiation to the
meromorphic function field modulo codiscrete equality.

This module is source preparation for the native Leaner-01 work check.
-/

noncomputable section

open Filter Set Topology

namespace MeromorphicOn.FunctionRing

variable {U : Set ℂ}
  [Fact (IsConnected U)] [(codiscreteWithin U).NeBot]

local notation "K" => MeromorphicOn.functionRing ℂ ℂ U
local notation "G" => Germ (codiscreteWithin U) ℂ

def representative (a : K) : ℂ → ℂ :=
  Classical.choose (MeromorphicOn.mem_functionRing_iff.mp a.property)

theorem representative_meromorphic (a : K) :
    MeromorphicOn (representative a) U :=
  (Classical.choose_spec (MeromorphicOn.mem_functionRing_iff.mp a.property)).1

theorem representative_germ (a : K) :
    (representative a : G) = a.1 :=
  (Classical.choose_spec (MeromorphicOn.mem_functionRing_iff.mp a.property)).2

/-- Differentiation of a meromorphic germ, represented by any meromorphic
function in its codiscrete equivalence class. -/
def meromorphicDeriv (a : K) : K :=
  ⟨(deriv (representative a) : G),
    MeromorphicOn.coe_mem_functionRing
      (MeromorphicOn.deriv (representative_meromorphic a))⟩

theorem meromorphicDeriv_add (a b : K) :
    meromorphicDeriv (a + b) = meromorphicDeriv a + meromorphicDeriv b := by
  apply Subtype.ext
  apply Germ.coe_eq.2
  let f := representative (a + b)
  let g := representative a
  let h := representative b
  have hfg : f =ᶠ[codiscreteWithin U] (g + h) := by
    apply Germ.coe_eq.mp
    change (f : G) = (g + h : G)
    rw [representative_germ, representative_germ, representative_germ]
    rfl
  have hderiv := MeromorphicOn.deriv_eventuallyEq_codiscreteWithin
    (representative_meromorphic (a + b))
    ((representative_meromorphic a).add (representative_meromorphic b)) hfg
  have hga := (representative_meromorphic a).analyticAt_mem_codiscreteWithin
  have hha := (representative_meromorphic b).analyticAt_mem_codiscreteWithin
  have hsum : deriv (g + h) =ᶠ[codiscreteWithin U] (deriv g + deriv h) := by
    filter_upwards [hga, hha] with z hgz hhz
    exact deriv_add hgz.differentiableAt hhz.differentiableAt
  filter_upwards [hderiv, hsum] with z hz₁ hz₂
  exact hz₁.trans hz₂

theorem meromorphicDeriv_smul (c : ℂ) (a : K) :
    meromorphicDeriv (c • a) = c • meromorphicDeriv a := by
  apply Subtype.ext
  apply Germ.coe_eq.2
  let f := representative (c • a)
  let g := representative a
  have hfg : f =ᶠ[codiscreteWithin U] (fun z => c * g z) := by
    apply Germ.coe_eq.mp
    change (f : G) = (fun z => c * g z : ℂ → ℂ)
    rw [show (f : G) = (c • a : K).1 from representative_germ _]
    change c • a.1 = (fun z => c * g z : ℂ → ℂ)
    rw [← representative_germ a]
    rfl
  have hderiv := MeromorphicOn.deriv_eventuallyEq_codiscreteWithin
    (representative_meromorphic (c • a))
    ((MeromorphicOn.const c).mul (representative_meromorphic a)) hfg
  have hga := (representative_meromorphic a).analyticAt_mem_codiscreteWithin
  have hscale : deriv (fun z => c * g z) =ᶠ[codiscreteWithin U]
      (fun z => c * deriv g z) := by
    filter_upwards [hga] with z hgz
    simpa using deriv_const_smul c hgz.differentiableAt
  filter_upwards [hderiv, hscale] with z hz₁ hz₂
  exact hz₁.trans hz₂

theorem meromorphicDeriv_mul (a b : K) :
    meromorphicDeriv (a * b) =
      a * meromorphicDeriv b + b * meromorphicDeriv a := by
  apply Subtype.ext
  change (deriv (representative (a * b)) : G) =
    a.1 * (deriv (representative b) : G) + b.1 * (deriv (representative a) : G)
  rw [← representative_germ a, ← representative_germ b]
  apply Germ.coe_eq.2
  let f := representative (a * b)
  let g := representative a
  let h := representative b
  have hfg : f =ᶠ[codiscreteWithin U] (g * h) := by
    apply Germ.coe_eq.mp
    change (f : G) = (g * h : G)
    rw [representative_germ, representative_germ, representative_germ]
    rfl
  have hderiv := MeromorphicOn.deriv_eventuallyEq_codiscreteWithin
    (representative_meromorphic (a * b))
    ((representative_meromorphic a).mul (representative_meromorphic b)) hfg
  have hga := (representative_meromorphic a).analyticAt_mem_codiscreteWithin
  have hha := (representative_meromorphic b).analyticAt_mem_codiscreteWithin
  have hprod : deriv (g * h) =ᶠ[codiscreteWithin U]
      (fun z => g z * deriv h z + h z * deriv g z) := by
    filter_upwards [hga, hha] with z hgz hhz
    rw [deriv_mul hgz.differentiableAt hhz.differentiableAt]
    ring
  filter_upwards [hderiv, hprod] with z hz₁ hz₂
  simpa [mul_comm, mul_left_comm, mul_assoc] using hz₁.trans hz₂

/-- Differentiation agrees with every meromorphic representative. -/
theorem meromorphicDeriv_ofFun (f : ℂ → ℂ) (hf : MeromorphicOn f U) :
    (meromorphicDeriv (⟨(f : G), MeromorphicOn.coe_mem_functionRing hf⟩ : K)).1 =
      (deriv f : G) := by
  let a : K := ⟨(f : G), MeromorphicOn.coe_mem_functionRing hf⟩
  have he : representative a =ᶠ[codiscreteWithin U] f :=
    Germ.coe_eq.mp (representative_germ a)
  exact Germ.coe_eq.mpr
    (MeromorphicOn.deriv_eventuallyEq_codiscreteWithin
      (representative_meromorphic a) hf he)

/-- The C-linear map induced by complex differentiation. -/
def derivLinear : K →ₗ[ℂ] K where
  toFun := meromorphicDeriv
  map_add' := meromorphicDeriv_add
  map_smul' := meromorphicDeriv_smul

/-- The induced complex derivation on the meromorphic function field. -/
def meromorphicDerivation : Derivation ℂ K K :=
  Derivation.mk' derivLinear (by
    intro a b
    simpa [smul_eq_mul, derivLinear] using meromorphicDeriv_mul a b)

end MeromorphicOn.FunctionRing

end
