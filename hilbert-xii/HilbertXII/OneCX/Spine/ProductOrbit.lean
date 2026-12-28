import Mathlib

/-! BX87. Independent automorphisms of two factors in a compositum.
The trace form makes each product of dual basis elements a coordinate
on the composite orbit. No product basis is supplied. -/

namespace HilbertXII.RayIdentification

noncomputable section

open Module

/-- The bijection of automorphism sets and its compatibility on the two fields. -/
structure ProductAction (K M D P : Type*) [Field K] [Field M] [Field D] [Field P]
    [Algebra K M] [Algebra K D] [Algebra K P] [Algebra M P] [Algebra D P]
    [IsScalarTower K M P] [IsScalarTower K D P] where
  equiv : (P ≃ₐ[K] P) ≃ ((M ≃ₐ[K] M) × (D ≃ₐ[K] D))
  left : ∀ (σ : P ≃ₐ[K] P) (x : M),
    σ (algebraMap M P x) = algebraMap M P ((equiv σ).1 x)
  right : ∀ (σ : P ≃ₐ[K] P) (y : D),
    σ (algebraMap D P y) = algebraMap D P ((equiv σ).2 y)

variable {K M D P : Type*} [Field K] [Field M] [Field D] [Field P]
  [Algebra K M] [Algebra K D] [Algebra K P] [Algebra M P] [Algebra D P]
  [IsScalarTower K M P] [IsScalarTower K D P]
  [FiniteDimensional K M] [FiniteDimensional K D] [FiniteDimensional K P]
  [IsGalois K M] [IsGalois K D] [IsGalois K P]

/-- On products of elements of the two fields, the absolute trace factors. -/
theorem product_trace (A : ProductAction K M D P) (x : M) (y : D) :
    Algebra.trace K P (algebraMap M P x * algebraMap D P y) =
      Algebra.trace K M x * Algebra.trace K D y := by
  classical
  apply (algebraMap K P).injective
  rw [trace_eq_sum_automorphisms, map_mul (algebraMap K P),
    IsScalarTower.algebraMap_apply K M P (Algebra.trace K M x),
    IsScalarTower.algebraMap_apply K D P (Algebra.trace K D y),
    trace_eq_sum_automorphisms, trace_eq_sum_automorphisms, map_sum, map_sum]
  calc
    _ = ∑ p : (M ≃ₐ[K] M) × (D ≃ₐ[K] D),
          algebraMap M P (p.1 x) * algebraMap D P (p.2 y) := by
      refine Fintype.sum_equiv A.equiv _ _ ?_
      intro σ
      rw [map_mul σ, A.left, A.right]
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

/-- Multiplication of normal elements gives a normal element in the compositum. -/
theorem product_orbit_independent (A : ProductAction K M D P) (u : M) (z : D)
    (hiu : LinearIndependent K (fun σ : M ≃ₐ[K] M => σ u))
    (hiz : LinearIndependent K (fun σ : D ≃ₐ[K] D => σ z)) :
    LinearIndependent K (fun σ : P ≃ₐ[K] P =>
      σ (algebraMap M P u * algebraMap D P z)) := by
  classical
  let B : Basis (M ≃ₐ[K] M) K M := basisOfLinearIndependentOfCardEqFinrank hiu
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K M))
  let C : Basis (D ≃ₐ[K] D) K D := basisOfLinearIndependentOfCardEqFinrank hiz
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K D))
  have hb (σ : M ≃ₐ[K] M) : B σ = σ u := by
    unfold B
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hc (σ : D ≃ₐ[K] D) : C σ = σ z := by
    unfold C
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  apply Fintype.linearIndependent_iff.mpr
  intro f hf τ
  let w : P := algebraMap M P u * algebraMap D P z
  let e : P →ₗ[K] K := Algebra.traceForm K P
    (algebraMap M P (B.traceDual (A.equiv τ).1) *
      algebraMap D P (C.traceDual (A.equiv τ).2))
  have eval (σ : P ≃ₐ[K] P) : e (σ w) = if σ = τ then 1 else 0 := by
    unfold e w
    rw [Algebra.traceForm_apply, map_mul σ, A.left, A.right, mul_mul_mul_comm,
      ← map_mul (algebraMap M P), ← map_mul (algebraMap D P), product_trace A,
      ← hb, ← hc, Basis.trace_traceDual_mul, Basis.trace_traceDual_mul]
    by_cases h : σ = τ
    · simp [h]
    · rw [if_neg h]
      by_cases h₁ : (A.equiv σ).1 = (A.equiv τ).1
      · have h₂ : (A.equiv σ).2 ≠ (A.equiv τ).2 :=
          fun he => h (A.equiv.injective (Prod.ext h₁ he))
        rw [if_neg h₂, mul_zero]
      · rw [if_neg h₁, zero_mul]
  change (∑ σ : P ≃ₐ[K] P, f σ • σ w) = 0 at hf
  have he : (∑ σ : P ≃ₐ[K] P, e (f σ • σ w)) = 0 := by
    rw [← map_sum, hf, map_zero]
  have hs : (∑ σ : P ≃ₐ[K] P, e (f σ • σ w)) = e (f τ • τ w) := by
    refine Finset.sum_eq_single_of_mem τ (Finset.mem_univ _) ?_
    intro σ _ hστ
    rw [map_smul, eval, if_neg hστ, smul_zero]
  rw [hs, map_smul, eval, if_pos rfl, smul_eq_mul, mul_one] at he
  exact he

/-- The factor on the quadratic side can itself be built by iterating this lemma. -/
theorem product_orbit (A : ProductAction K M D P) (u : M) (z : D)
    (hu : Algebra.trace K M u = 1) (hz : Algebra.trace K D z = 1)
    (hiu : LinearIndependent K (fun σ : M ≃ₐ[K] M => σ u))
    (hiz : LinearIndependent K (fun σ : D ≃ₐ[K] D => σ z)) :
    Algebra.trace K P (algebraMap M P u * algebraMap D P z) = 1 ∧
    LinearIndependent K (fun σ : P ≃ₐ[K] P =>
      σ (algebraMap M P u * algebraMap D P z)) :=
  ⟨by rw [product_trace A, hu, hz, one_mul], product_orbit_independent A u z hiu hiz⟩

section SignFactors

variable {ι : Type*} [Fintype ι]

/-- The factor on the quadratic side of equation (140). -/
def halfProduct (x : ι → D) : D := ∏ i, ((1 + x i) / 2)

private def signHalf (x : D) (b : Bool) : D := (1 + (if b then -x else x)) / 2

private theorem map_signHalf (σ : D ≃ₐ[K] D) (x : D) (b : Bool) :
    σ (signHalf x b) = signHalf (σ x) b := by
  have htwo : σ (2 : D) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one]
  cases b <;> simp [signHalf, htwo]

private theorem signHalf_pair [CharZero D] {x : D} (hx : x ≠ 0) (a b : Bool) :
    (∑ c : Bool, signHalf ((if c then -x else x)⁻¹) a *
      signHalf (if c then -x else x) b) = if a = b then (1 : D) else 0 := by
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp [signHalf] <;> field_simp <;> ring

variable [DecidableEq ι]

private theorem trace_sign_product (e : (D ≃ₐ[K] D) ≃ (ι → Bool))
    (y : D) (v : ι → Bool → D)
    (hy : ∀ σ : D ≃ₐ[K] D, σ y = ∏ i, v i (e σ i)) :
    algebraMap K D (Algebra.trace K D y) = ∏ i, ∑ b, v i b := by
  rw [trace_eq_sum_automorphisms, Fintype.prod_sum (κ := fun _ : ι => Bool) v]
  exact Fintype.sum_equiv e _ _ hy

/-- Independent sign changes suffice for normality of the entire quadratic factor.
The trace-dual vector uses the reciprocal of each radical with the same sign. -/
theorem halfProduct_orbit [CharZero D] (x : ι → D) (hx : ∀ i, x i ≠ 0)
    (e : (D ≃ₐ[K] D) ≃ (ι → Bool))
    (h : ∀ (σ : D ≃ₐ[K] D) (i : ι), σ (x i) = if e σ i then -x i else x i) :
    Algebra.trace K D (halfProduct x) = 1 ∧
    LinearIndependent K (fun σ : D ≃ₐ[K] D => σ (halfProduct x)) := by
  classical
  have act (σ : D ≃ₐ[K] D) :
      σ (halfProduct x) = ∏ i, signHalf (x i) (e σ i) := by
    unfold halfProduct
    rw [map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    simpa [signHalf, h σ i] using map_signHalf σ (x i) false
  constructor
  · apply (algebraMap K D).injective
    rw [trace_sign_product e _ (fun i b => signHalf (x i) b) act, map_one]
    refine Finset.prod_eq_one ?_
    intro i _
    rw [Fintype.sum_bool]
    simp [signHalf] <;> ring
  apply Fintype.linearIndependent_iff.mpr
  intro f hf τ
  let v : D := ∏ i, signHalf ((x i)⁻¹) (e τ i)
  let c : D →ₗ[K] K := Algebra.traceForm K D v
  have eval (σ : D ≃ₐ[K] D) :
      c (σ (halfProduct x)) = if σ = τ then 1 else 0 := by
    let r : ι → Bool → D := fun i b =>
      signHalf ((if b then -x i else x i)⁻¹) (e τ i) *
        signHalf (if b then -x i else x i) (e σ i)
    have hv (γ : D ≃ₐ[K] D) :
        γ (v * σ (halfProduct x)) = ∏ i, r i (e γ i) := by
      unfold v
      rw [act, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_congr rfl ?_
      intro i _
      unfold r
      rw [map_mul, map_signHalf, map_signHalf, map_inv₀, h γ i]
    apply (algebraMap K D).injective
    unfold c
    rw [Algebra.traceForm_apply, trace_sign_product e _ r hv]
    have hr (i : ι) : (∑ b, r i b) = if e τ i = e σ i then 1 else 0 :=
      signHalf_pair (hx i) (e τ i) (e σ i)
    by_cases hστ : σ = τ
    · rw [if_pos hστ, map_one]
      refine Finset.prod_eq_one ?_
      intro i _
      rw [hr i, hστ, if_pos rfl]
    · have hne : ¬ ∀ i, e τ i = e σ i :=
        fun he => hστ (e.injective (funext he)).symm
      obtain ⟨i, hi⟩ := not_forall.mp hne
      rw [if_neg hστ, map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hr i).trans (if_neg hi))
  have hs : (∑ σ : D ≃ₐ[K] D, c (f σ • σ (halfProduct x))) = 0 := by
    rw [← map_sum, hf, map_zero]
  have hsingle : (∑ σ : D ≃ₐ[K] D, c (f σ • σ (halfProduct x))) =
      c (f τ • τ (halfProduct x)) := by
    refine Finset.sum_eq_single_of_mem τ (Finset.mem_univ _) ?_
    intro σ _ hστ
    rw [map_smul, eval, if_neg hστ, smul_zero]
  rw [hsingle, map_smul, eval, if_pos rfl, smul_eq_mul, mul_one] at hs
  exact hs

end SignFactors

end
end HilbertXII.RayIdentification
