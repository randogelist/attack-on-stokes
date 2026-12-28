import Mathlib

/-!
A single trace-one normal element for a finite Galois extension.
Its relative traces generate every intermediate field. For a Galois
intermediate field, the conjugates of the trace form a normal basis.
-/

namespace HilbertXII.RayIdentification

noncomputable section

open Module

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [FiniteDimensional K F]

/-- A coordinate separating the identity conjugate from all others
proves linear independence by translating that coordinate. -/
private theorem orbit_independent (x : F) (e : F →ₗ[K] K)
    (hone : e x ≠ 0) (hoff : ∀ σ : F ≃ₐ[K] F, σ ≠ 1 → e (σ x) = 0) :
    LinearIndependent K (fun σ : F ≃ₐ[K] F => σ x) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf τ
  let c : F →ₗ[K] K := e.comp τ.symm.toLinearEquiv.toLinearMap
  have hc : c (τ x) = e x := by
    change e (τ.symm (τ x)) = e x
    rw [τ.symm_apply_apply]
  have hs : (∑ σ : F ≃ₐ[K] F, c (f σ • σ x)) = c (f τ • τ x) := by
    refine Finset.sum_eq_single_of_mem τ (Finset.mem_univ _) ?_
    intro σ _ hστ
    have hz : c (σ x) = 0 := by
      change e ((τ⁻¹ * σ) x) = 0
      apply hoff
      intro h
      exact hστ (inv_mul_eq_one.mp h).symm
    rw [map_smul, hz, smul_zero]
  have ht := congrArg (fun w : F => c w) hf
  change c (∑ σ : F ≃ₐ[K] F, f σ • σ x) = c 0 at ht
  rw [map_sum, hs, map_smul, hc, map_zero, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_right hone

variable [IsGalois K F]

/-- Only the identity in the relative Galois group contributes to the
identity coordinate of a relative trace. -/
private theorem trace_coord (E : IntermediateField K F) (x : F) (e : F →ₗ[K] K)
    (hoff : ∀ σ : F ≃ₐ[K] F, σ ≠ 1 → e (σ x) = 0) :
    e (algebraMap E F (Algebra.trace E F x)) = e x := by
  classical
  rw [trace_eq_sum_automorphisms, map_sum]
  change (∑ σ : F ≃ₐ[E] F, e (σ x)) = e ((1 : F ≃ₐ[E] F) x)
  refine Finset.sum_eq_single_of_mem (1 : F ≃ₐ[E] F) (Finset.mem_univ _) ?_
  intro σ _ hσ
  apply hoff (σ.restrictScalars K)
  intro heq
  apply hσ
  exact AlgEquiv.ext fun y => DFunLike.congr_fun heq y

/-- Off the fixing subgroup, every summand misses the identity coordinate. -/
private theorem trace_coord_zero (E : IntermediateField K F) (x : F) (e : F →ₗ[K] K)
    (hoff : ∀ σ : F ≃ₐ[K] F, σ ≠ 1 → e (σ x) = 0)
    (σ : F ≃ₐ[K] F) (hσ : σ ∉ E.fixingSubgroup) :
    e (σ (algebraMap E F (Algebra.trace E F x))) = 0 := by
  classical
  rw [trace_eq_sum_automorphisms, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro τ _
  apply hoff (σ * τ.restrictScalars K)
  intro h
  apply hσ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have heq : σ (τ y) = y := DFunLike.congr_fun h y
  have hfix : τ y = y := τ.commutes (⟨y, hy⟩ : E)
  rwa [hfix] at heq

/-- Relative trace generation for any element with an orbit coordinate.
No normality of the intermediate field is needed. -/
theorem trace_adjoin_of_coord (E : IntermediateField K F) (x : F) (e : F →ₗ[K] K)
    (hone : e x ≠ 0) (hoff : ∀ σ : F ≃ₐ[K] F, σ ≠ 1 → e (σ x) = 0) :
    IntermediateField.adjoin K ({algebraMap E F (Algebra.trace E F x)} : Set F) = E := by
  let t : E := Algebra.trace E F x
  let A := IntermediateField.adjoin K ({algebraMap E F t} : Set F)
  change A = E
  have hAE : A ≤ E := IntermediateField.adjoin_simple_le_iff.mpr t.property
  have hsub : A.fixingSubgroup ≤ E.fixingSubgroup := by
    intro σ hσ
    by_contra h
    have hf : σ (algebraMap E F t) = algebraMap E F t :=
      (IntermediateField.mem_fixingSubgroup_iff A σ).mp hσ _
        (IntermediateField.mem_adjoin_simple_self K (algebraMap E F t))
    have hz := trace_coord_zero E x e hoff σ h
    change e (σ (algebraMap E F t)) = 0 at hz
    rw [hf] at hz
    exact hone ((trace_coord E x e hoff).symm.trans hz)
  have hEA : E ≤ IntermediateField.fixedField A.fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).mpr hsub
  rw [IsGalois.fixedField_fixingSubgroup] at hEA
  exact le_antisymm hAE hEA

/-- The downstairs identity coordinate is the restriction of the upstairs one. -/
theorem trace_independent_of_coord (E : IntermediateField K F)
    (x : F) (e : F →ₗ[K] K) (hone : e x ≠ 0)
    (hoff : ∀ σ : F ≃ₐ[K] F, σ ≠ 1 → e (σ x) = 0) :
    LinearIndependent K (fun σ : E ≃ₐ[K] E => σ (Algebra.trace E F x)) := by
  let e' : E →ₗ[K] K := e.comp E.val.toLinearMap
  apply orbit_independent (Algebra.trace E F x) e'
  · change e (algebraMap E F (Algebra.trace E F x)) ≠ 0
    rw [trace_coord E x e hoff]
    exact hone
  · intro σ hσ
    have h : σ.liftNormal F ∉ E.fixingSubgroup := by
      intro hfix
      apply hσ
      apply AlgEquiv.ext
      intro y
      apply (algebraMap E F).injective
      change algebraMap E F (σ y) = algebraMap E F y
      rw [← σ.liftNormal_commutes F y]
      exact (IntermediateField.mem_fixingSubgroup_iff E _).mp hfix _ y.property
    change e (algebraMap E F (σ (Algebra.trace E F x))) = 0
    rw [← σ.liftNormal_commutes F]
    exact trace_coord_zero E x e hoff _ h

section Normalization

variable (K F)

private def rayCoord : F →ₗ[K] K := (IsGalois.normalBasis K F).coord 1

private theorem rayCoord_base :
    rayCoord K F (IsGalois.normalBasis K F 1) = 1 := by
  classical
  rw [rayCoord, Basis.coord_apply, Basis.repr_self_apply, if_pos rfl]

private theorem rayCoord_off (σ : F ≃ₐ[K] F) (hσ : σ ≠ 1) :
    rayCoord K F (σ (IsGalois.normalBasis K F 1)) = 0 := by
  classical
  rw [← IsGalois.normalBasis_apply, rayCoord, Basis.coord_apply,
    Basis.repr_self_apply, if_neg hσ]

theorem normalBasis_trace_ne_zero :
    Algebra.trace K F (IsGalois.normalBasis K F 1) ≠ 0 := by
  classical
  have h : rayCoord K F
      (algebraMap K F (Algebra.trace K F (IsGalois.normalBasis K F 1))) = 1 := by
    rw [trace_eq_sum_automorphisms, map_sum]
    rw [Finset.sum_eq_single_of_mem (1 : F ≃ₐ[K] F) (Finset.mem_univ _)]
    · exact rayCoord_base K F
    · exact fun σ _ hσ => rayCoord_off K F σ hσ
  intro hz
  rw [hz, map_zero, map_zero] at h
  exact zero_ne_one h

/-- One normal element of trace one, fixed before choosing any subfield. -/
def rayNormal : F :=
  (Algebra.trace K F (IsGalois.normalBasis K F 1))⁻¹ • IsGalois.normalBasis K F 1

theorem rayNormal_trace : Algebra.trace K F (rayNormal K F) = 1 := by
  rw [rayNormal, map_smul, smul_eq_mul, inv_mul_cancel₀ (normalBasis_trace_ne_zero K F)]

private theorem rayCoord_normal_ne : rayCoord K F (rayNormal K F) ≠ 0 := by
  rw [rayNormal, map_smul, rayCoord_base, smul_eq_mul, mul_one]
  exact inv_ne_zero (normalBasis_trace_ne_zero K F)

private theorem rayCoord_normal_off (σ : F ≃ₐ[K] F) (hσ : σ ≠ 1) :
    rayCoord K F (σ (rayNormal K F)) = 0 := by
  change rayCoord K F (σ.toLinearEquiv (rayNormal K F)) = 0
  rw [rayNormal, map_smul, map_smul]
  change (Algebra.trace K F (IsGalois.normalBasis K F 1))⁻¹ •
    rayCoord K F (σ (IsGalois.normalBasis K F 1)) = 0
  rw [rayCoord_off K F σ hσ, smul_zero]

theorem rayNormal_linearIndependent :
    LinearIndependent K (fun σ : F ≃ₐ[K] F => σ (rayNormal K F)) :=
  orbit_independent _ (rayCoord K F) (rayCoord_normal_ne K F) (rayCoord_normal_off K F)

end Normalization

/-- Each relative trace still has absolute trace one. -/
theorem rayTrace_trace (E : IntermediateField K F) :
    Algebra.trace K E (Algebra.trace E F (rayNormal K F)) = 1 := by
  rw [Algebra.trace_trace, rayNormal_trace]

/-- P08. One fixed upstairs generator works for all intermediate fields. -/
theorem trace_normalBasis_adjoin (E : IntermediateField K F) :
    IntermediateField.adjoin K
      ({algebraMap E F (Algebra.trace E F (rayNormal K F))} : Set F) = E :=
  trace_adjoin_of_coord E _ (rayCoord K F) (rayCoord_normal_ne K F) (rayCoord_normal_off K F)

/-- P09. Linear independence of the relative trace orbit. -/
theorem trace_normalBasis_linearIndependent (E : IntermediateField K F) :
    LinearIndependent K (fun σ : E ≃ₐ[K] E => σ (Algebra.trace E F (rayNormal K F))) :=
  trace_independent_of_coord E _ (rayCoord K F) (rayCoord_normal_ne K F)
    (rayCoord_normal_off K F)

/-- For Galois intermediate fields the orbit has the required cardinality. -/
def rayTraceBasis (E : IntermediateField K F) [IsGalois K E] :
    Module.Basis (E ≃ₐ[K] E) K E :=
  basisOfLinearIndependentOfCardEqFinrank
    (trace_normalBasis_linearIndependent E)
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K E))

theorem rayTraceBasis_apply (E : IntermediateField K F) [IsGalois K E] (σ : E ≃ₐ[K] E) :
    rayTraceBasis E σ = σ (Algebra.trace E F (rayNormal K F)) := by
  rw [rayTraceBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

end

end HilbertXII.RayIdentification
