import HilbertXII.Spine.Samples
import HilbertXII.Spine.Trace

/-! P01 and the attachment to a given finite abelian extension.
The labels are actual subgroups of its complex character group. -/

noncomputable section
namespace HilbertXII.RayIdentification

open scoped IsMulCommutative ComplexConjugate

abbrev RayChar (K F : Type*) [Field K] [Field F] [Algebra K F] :=
  (F ≃ₐ[K] F) →* ℂˣ

variable {K F H V : Type*} [Field K] [Field F] [Algebra K F]

section Duality

variable [FiniteDimensional K F] [IsAbelianGalois K F]

/-- The order on the annihilator subgroups is reversed. -/
def annihilator (A : Subgroup (RayChar K F)) : Subgroup (F ≃ₐ[K] F) :=
  (CommGroup.subgroupOrderIsoSubgroupMonoidHom (F ≃ₐ[K] F) ℂ).symm (OrderDual.toDual A)

theorem mem_annihilator (A : Subgroup (RayChar K F)) (g : F ≃ₐ[K] F) :
    g ∈ annihilator A ↔ ∀ χ ∈ A, χ g = 1 :=
  CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ A g

def rayField (A : Subgroup (RayChar K F)) : IntermediateField K F :=
  IntermediateField.fixedField (annihilator A)

theorem rayField_fixing (A : Subgroup (RayChar K F)) :
    (rayField A).fixingSubgroup = annihilator A :=
  IntermediateField.fixingSubgroup_fixedField _

theorem rayField_bijective (K F : Type*) [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [IsAbelianGalois K F] :
    Function.Bijective (rayField (K := K) (F := F)) := by
  let d := CommGroup.subgroupOrderIsoSubgroupMonoidHom (F ≃ₐ[K] F) ℂ
  constructor
  · intro A B he
    have h : (rayField A).fixingSubgroup = (rayField B).fixingSubgroup :=
      congrArg (fun E : IntermediateField K F => E.fixingSubgroup) he
    rw [rayField_fixing, rayField_fixing] at h
    have hd : OrderDual.toDual A = OrderDual.toDual B := d.symm.injective h
    exact congrArg OrderDual.ofDual hd
  · intro E
    refine ⟨(d E.fixingSubgroup).ofDual, ?_⟩
    change IntermediateField.fixedField (d.symm (d E.fixingSubgroup)) = E
    rw [d.symm_apply_apply, IsGalois.fixedField_fixingSubgroup]

theorem rayChar_card [Fintype (RayChar K F)] :
    Fintype.card (RayChar K F) = Module.finrank K F :=
  Fintype.card_eq_nat_card.trans
    ((CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (F ≃ₐ[K] F) ℂ).trans
      (IsGalois.card_aut_eq_finrank K F))

end Duality

variable [Group H]

/-- Pull a character back along the restriction from the common Galois closure. -/
def pullCharacter (res : H →* (F ≃ₐ[K] F)) (χ : RayChar K F) : H →* ℂ where
  toFun u := (χ (res u) : ℂ)
  map_one' := by simp
  map_mul' := by intro x y; simp

theorem pullCharacter_injective (res : H →* (F ≃ₐ[K] F)) (hr : Function.Surjective res) :
    Function.Injective (pullCharacter res) := by
  intro χ ψ he
  apply MonoidHom.ext
  intro g
  obtain ⟨u, rfl⟩ := hr g
  exact Units.ext (DFunLike.congr_fun he u)

/-- Arithmetic data at the auxiliary places before any subgroup is chosen.
The twist combines δ₀ and all sign-correcting quadratic factors. -/
structure RayTags (K F H V : Type*) [Field K] [Field F] [Algebra K F] [Group H] where
  res : H →* (F ≃ₐ[K] F)
  onto : Function.Surjective res
  signs : RayChar K F → V → ℂ
  twist : (V → ℂ) → H →* ℂ
  place : V → H
  sign_rule : ∀ i v, pullCharacter res i (place v) * twist (signs i) (place v) = signs i v

def RayTags.toTags (T : RayTags K F H V) : Tags (RayChar K F) H V where
  source := pullCharacter T.res
  faithful := pullCharacter_injective T.res T.onto
  signs := T.signs
  twist := T.twist
  atPlace := T.place
  read_sign := T.sign_rule

/-- External inputs for the analytic side of the theorem.
The intended functions are the primitive uncompleted Hecke L-functions. -/
structure RayData (K F H V : Type*) [Field K] [Field F] [Algebra K F] [Group H] where
  twistData : RayTags K F H V
  L : RayChar K F → ℂ → ℂ
  coeff : RayChar K F → ArithmeticFunction ℂ
  analytic : ∀ i, AnalyticOnNhd ℂ (L i) Set.univ
  expansion : ∀ i, Expansion (L i) (coeff i)
  conjugate : ∀ i (x : ℝ), conj (L i (x : ℂ)) = L i⁻¹ (x : ℂ)
  marked : MarkedPrimes coeff twistData.toTags.character

def RayData.family (D : RayData K F H V) : Family (RayChar K F) H V where
  tags := D.twistData.toTags
  L := D.L
  coeff := D.coeff
  analytic := D.analytic
  expansion := D.expansion
  conjugate := D.conjugate
  marked := D.marked

end HilbertXII.RayIdentification
end
