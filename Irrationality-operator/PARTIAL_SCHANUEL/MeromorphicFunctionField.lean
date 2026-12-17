import PARTIAL_SCHANUEL.GermAlgebraBackport
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# Meromorphic function field on a preconnected domain

Compatibility backport of the meromorphic function-ring construction for
the pinned Lean 4.33 Mathlib revision. The field is formed from meromorphic
functions modulo equality along `codiscreteWithin U`.
-/

open Filter Set Topology

namespace MeromorphicOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {𝕜' : Type*} [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [CompleteSpace 𝕜']
  {U : Set 𝕜} {f : 𝕜 → 𝕜'}

variable (𝕜 𝕜' U) in
def subalgebra : Subalgebra 𝕜 (𝕜 → 𝕜') where
  carrier := {f | MeromorphicOn f U}
  zero_mem' := MeromorphicOn.const 0
  one_mem' := MeromorphicOn.const 1
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg
  algebraMap_mem' c := MeromorphicOn.const (algebraMap 𝕜 𝕜' c)

@[simp] theorem mem_subalgebra_iff :
    f ∈ subalgebra 𝕜 𝕜' U ↔ MeromorphicOn f U := Iff.rfl

variable (𝕜 𝕜' U) in
def functionRing : Subalgebra 𝕜 (Germ (codiscreteWithin U) 𝕜') :=
  (subalgebra 𝕜 𝕜' U).map (Germ.coeAlgHom 𝕜 _)

theorem mem_functionRing_iff {γ : Germ (codiscreteWithin U) 𝕜'} :
    γ ∈ functionRing 𝕜 𝕜' U ↔
      ∃ f : 𝕜 → 𝕜', MeromorphicOn f U ∧
        (f : Germ (codiscreteWithin U) 𝕜') = γ :=
  Subalgebra.mem_map

theorem coe_mem_functionRing (hf : MeromorphicOn f U) :
    (f : Germ (codiscreteWithin U) 𝕜') ∈ functionRing 𝕜 𝕜' U :=
  mem_functionRing_iff.2 ⟨f, hf, rfl⟩

namespace FunctionRing

noncomputable instance : Inv (functionRing 𝕜 𝕜' U) where
  inv a := ⟨(a : Germ (codiscreteWithin U) 𝕜')⁻¹, by
    obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
    exact mem_functionRing_iff.2
      ⟨f⁻¹, hf.inv, by rw [Germ.coe_inv, hfa]⟩⟩

@[simp, norm_cast] theorem coe_inv (a : functionRing 𝕜 𝕜' U) :
    ((a⁻¹ : functionRing 𝕜 𝕜' U) : Germ (codiscreteWithin U) 𝕜') =
      (a : Germ (codiscreteWithin U) 𝕜')⁻¹ := rfl

noncomputable instance : Div (functionRing 𝕜 𝕜' U) where
  div a b := a * b⁻¹

protected theorem div_eq_mul_inv (a b : functionRing 𝕜 𝕜' U) :
    a / b = a * b⁻¹ := rfl

@[simp, norm_cast] theorem coe_div (a b : functionRing 𝕜 𝕜' U) :
    ((a / b : functionRing 𝕜 𝕜' U) : Germ (codiscreteWithin U) 𝕜') =
      (a : Germ (codiscreteWithin U) 𝕜') /
        (b : Germ (codiscreteWithin U) 𝕜') :=
  (div_eq_mul_inv _ _).symm

protected theorem inv_zero :
    (0 : functionRing 𝕜 𝕜' U)⁻¹ = 0 :=
  Subtype.ext (congrArg Germ.ofFun (funext fun _ => inv_zero))

noncomputable instance instDivInvMonoid :
    DivInvMonoid (functionRing 𝕜 𝕜' U) where
  zpow n a := ⟨(a : Germ (codiscreteWithin U) 𝕜') ^ n, by
    obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
    exact mem_functionRing_iff.2
      ⟨f ^ n, hf.zpow n, by rw [← hfa]; rfl⟩⟩
  zpow_zero' a := Subtype.ext (DivInvMonoid.zpow_zero' (a : Germ (codiscreteWithin U) 𝕜'))
  zpow_succ' n a := Subtype.ext (DivInvMonoid.zpow_succ' n (a : Germ (codiscreteWithin U) 𝕜'))
  zpow_neg' n a := Subtype.ext (DivInvMonoid.zpow_neg' n (a : Germ (codiscreteWithin U) 𝕜'))

@[simp, norm_cast] theorem coe_zpow
    (a : functionRing 𝕜 𝕜' U) (n : ℤ) :
    ((a ^ n : functionRing 𝕜 𝕜' U) : Germ (codiscreteWithin U) 𝕜') =
      (a : Germ (codiscreteWithin U) 𝕜') ^ n := rfl

theorem nontrivial (h : (codiscreteWithin U).NeBot) :
    Nontrivial (functionRing 𝕜 𝕜' U) :=
  ⟨0, 1, fun hcon => zero_ne_one
    (α := 𝕜') (Germ.const_inj.1 (congrArg Subtype.val hcon))⟩

instance [h₁U : Fact (IsConnected U)] [h₂U : (codiscreteWithin U).NeBot] :
    Nontrivial (functionRing 𝕜 𝕜' U) :=
  nontrivial (h₂U)

theorem mul_inv_cancel (hU : IsConnected U)
    {a : functionRing 𝕜 𝕜' U} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
  have h0 : ¬ f =ᶠ[codiscreteWithin U] 0 := by
    intro h
    apply ha
    apply Subtype.ext
    exact hfa.symm.trans (Germ.coe_eq.2 h)
  have hexists : ∃ u ∈ U, meromorphicOrderAt f u ≠ ⊤ := by
    by_contra hnone
    have htop : ∀ u ∈ U, meromorphicOrderAt f u = ⊤ := by
      intro u hu
      by_contra hne
      exact hnone ⟨u, hu, hne⟩
    apply h0
    rw [EventuallyEq, Filter.Eventually,
      mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro u hu
    exact Filter.mem_of_superset (meromorphicOrderAt_eq_top_iff.mp (htop u hu)) (fun z hz => Or.inl hz)
  have horder : ∀ v ∈ U, meromorphicOrderAt f v ≠ ⊤ :=
    (hf.exists_meromorphicOrderAt_ne_top_iff_forall_mem hU).mp hexists
  have hne := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hf horder
  apply Subtype.ext
  change (a.1 : Germ (codiscreteWithin U) 𝕜') * a.1⁻¹ = 1
  rw [← hfa]
  apply Germ.coe_eq.2
  filter_upwards [hne] with z hz
  simp [hz]

theorem isField [h₁U : Fact (IsConnected U)] [h₂U : (codiscreteWithin U).NeBot] :
    IsField (functionRing 𝕜 𝕜' U) where
  exists_pair_ne :=
    (nontrivial (h₂U)).exists_pair_ne
  mul_comm := mul_comm
  mul_inv_cancel ha := ⟨_, FunctionRing.mul_inv_cancel h₁U.out ha⟩

noncomputable instance instField [Fact (IsConnected U)] [(codiscreteWithin U).NeBot] :
    Field (functionRing 𝕜 𝕜' U) where
  mul_inv_cancel _ ha :=
    FunctionRing.mul_inv_cancel (Fact.out (p := IsConnected U)) ha
  inv_zero := FunctionRing.inv_zero
  nnratCast q := ⟨((fun _ => (q : 𝕜') : 𝕜 → 𝕜') : Germ (codiscreteWithin U) 𝕜'),
    coe_mem_functionRing (MeromorphicOn.const _)⟩
  nnratCast_def q := Subtype.ext <| congrArg Germ.ofFun <| funext fun _ =>
    (NNRat.cast_def q).trans (div_eq_mul_inv _ _)
  nnqsmul q a := ⟨q • (a : Germ (codiscreteWithin U) 𝕜'), by
    obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
    refine mem_functionRing_iff.2 ⟨fun z => (q : 𝕜') * f z,
      (MeromorphicOn.const _).mul hf, ?_⟩
    rw [← hfa]
    exact congrArg Germ.ofFun (funext fun z => (NNRat.smul_def q (f z)).symm)⟩
  nnqsmul_def q a := by
    obtain ⟨a, ha⟩ := a
    induction a using Germ.inductionOn with
    | _ f => exact Subtype.ext (congrArg Germ.ofFun (funext fun z => NNRat.smul_def q (f z)))
  ratCast q := ⟨((fun _ => (q : 𝕜') : 𝕜 → 𝕜') : Germ (codiscreteWithin U) 𝕜'),
    coe_mem_functionRing (MeromorphicOn.const _)⟩
  ratCast_def q := Subtype.ext <| congrArg Germ.ofFun <| funext fun _ =>
    (Rat.cast_def q).trans (div_eq_mul_inv _ _)
  qsmul q a := ⟨q • (a : Germ (codiscreteWithin U) 𝕜'), by
    obtain ⟨f, hf, hfa⟩ := mem_functionRing_iff.1 a.property
    refine mem_functionRing_iff.2 ⟨fun z => (q : 𝕜') * f z,
      (MeromorphicOn.const _).mul hf, ?_⟩
    rw [← hfa]
    exact congrArg Germ.ofFun (funext fun z => (Rat.smul_def q (f z)).symm)⟩
  qsmul_def q a := by
    obtain ⟨a, ha⟩ := a
    induction a using Germ.inductionOn with
    | _ f => exact Subtype.ext (congrArg Germ.ofFun (funext fun z => Rat.smul_def q (f z)))

end FunctionRing

end MeromorphicOn