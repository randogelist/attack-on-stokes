import FRONTIER_PRIME.Euler.CompletionZeros
import FRONTIER_PRIME.AxisUnit.Reflection

/-! Separate the completion theorem from the passage between the entire
function's divisor and the frozen index of zeros of the continuation. -/
namespace FrontierPrime.Expanded
open Filter TheEndOfRH
open scoped Topology
attribute [local instance] kFieldNumberField
set_option autoImplicit false

abbrev EntireZeroIndex (Q : ℂ → ℂ) :=
  Σ z : {z : ℂ // Q z = 0}, Fin (analyticOrderNatAt Q z.val)

variable {m n : ℕ} (F : DedekindContinuation (KField m n)) {Q : ℂ → ℂ}

theorem completion_divisor_equiv
    (hd : Differentiable ℂ Q)
    (hc : ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z =
      completed (rCount m n) (cCount m n) (logDiscK m n) F.value z)
    (hs : ∀ z, Q (1 - z) = Q z) :
    ∃ e : ZeroIndex F ≃ EntireZeroIndex Q, ∀ i, (e i).1.val = zeroValue F i := by
  let Z := {z : ℂ // InCriticalStrip z ∧ F.value z = 0}
  let W := {z : ℂ // Q z = 0}
  have hz := completion_zero_iff F hd.continuous.continuousAt hc hs
  let e : Z ≃ W :=
    { toFun := fun z => ⟨z.val, (hz _).mpr z.property⟩
      invFun := fun z => ⟨z.val, (hz _).mp z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (z : ℂ) (h : InCriticalStrip z) :
      Q z = FrontierPrime.AU.completed (rCount m n) (cCount m n)
        (logDiscK m n) F.value z := by
    refine hc z h.1 ?_
    intro h1
    have hh := h.2
    rw [h1, Complex.one_re] at hh
    exact lt_irrefl _ hh
  have hm (z : Z) : analyticOrderNatAt F.value z.val =
      analyticOrderNatAt Q (e z).val :=
    congrArg ENat.toNat (FrontierPrime.AU.completion_on_strip hd he z.val z.property.1).2
  let B (z : Z) := Fin (analyticOrderNatAt F.value z.val)
  let C (z : W) := Fin (analyticOrderNatAt Q z.val)
  refine ⟨Equiv.sigmaCongr (β₁ := B) (β₂ := C) e (fun z => finCongr (hm z)), ?_⟩
  intro i
  rfl

theorem E09_of_entire_factorization
    (hd : Differentiable ℂ Q)
    (hc : ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z =
      completed (rCount m n) (cCount m n) (logDiscK m n) F.value z)
    (hs : ∀ z, Q (1 - z) = Q z)
    (hp : ∃ A B : ℂ, TendstoLocallyUniformlyOn
      (fun S : Finset (EntireZeroIndex Q) => fun z : ℂ =>
        exponential A B z * ∏ i ∈ S, genusFactor i.1.val z) Q atTop Set.univ) :
    E09_HadamardProduct F := by
  obtain ⟨A, B, hl⟩ := hp
  obtain ⟨e, he⟩ := completion_divisor_equiv F hd hc hs
  refine ⟨Q, A, B, hc, hs, ?_⟩
  intro u hu x hx
  obtain ⟨V, hV, h⟩ := hl u hu x hx
  refine ⟨V, hV, ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨T.map e.symm.toEmbedding, ?_⟩
  intro S hS y hy
  have incl : T ⊆ S.map e.toEmbedding := by
    intro i hi
    exact Finset.mem_map.mpr ⟨e.symm i,
      hS (Finset.mem_map_of_mem e.symm.toEmbedding hi), e.apply_symm_apply i⟩
  have hmem := hT _ incl y hy
  simpa only [Finset.prod_map, Equiv.toEmbedding_apply, he] using hmem

end FrontierPrime.Expanded
