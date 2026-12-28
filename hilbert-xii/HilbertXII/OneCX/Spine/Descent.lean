import HilbertXII.main
import HilbertXII.OneCX.Spine.ProductOrbit
import HilbertXII.OneCX.Spine.Resolvent
import HilbertXII.OneCX.Spine.Primitive

/-! BX85–BX88. All traces use the newly constructed normal element.
The ray field is a supplied intermediate field of the compositum. -/

noncomputable section
namespace HilbertXII.RayIdentification

open Module

section Descent
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [FiniteDimensional K F] [IsGalois K F]

/-- An orbit basis with fixed trace. -/
def NormalOne (K : Type*) [Field K] [Algebra K F] (a : F) : Prop :=
  Algebra.trace K F a = 1 ∧ LinearIndependent K (fun σ : F ≃ₐ[K] F => σ a)

/-- The generator and the entire normal orbit of its trace, for the actual a. -/
def TraceOutput (a : F) (E : IntermediateField K F) : Prop :=
  IntermediateField.adjoin K ({algebraMap E F (Algebra.trace E F a)} : Set F) = E ∧
  Algebra.trace K E (Algebra.trace E F a) = 1 ∧
  ∃ b : Basis (E ≃ₐ[K] E) K E, ∀ σ : E ≃ₐ[K] E, b σ = σ (Algebra.trace E F a)

theorem NormalOne.descend {a : F} (ha : NormalOne K a)
    (E : IntermediateField K F) [IsGalois K E] : TraceOutput a E := by
  classical
  let B : Basis (F ≃ₐ[K] F) K F := basisOfLinearIndependentOfCardEqFinrank ha.2
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K F))
  have hb (σ : F ≃ₐ[K] F) : B σ = σ a := by
    unfold B
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact supplied_trace_descent a B hb ha.1 E

theorem TraceOutput.normal {a : F} {E : IntermediateField K F}
    (h : TraceOutput a E) : NormalOne K (Algebra.trace E F a) := by
  obtain ⟨_, ht, B, hb⟩ := h
  have he : (fun σ : E ≃ₐ[K] E => σ (Algebra.trace E F a)) = ⇑B :=
    funext fun σ => (hb σ).symm
  refine ⟨ht, ?_⟩
  rw [he]
  exact B.linearIndependent

end Descent

section Composite
variable {K M D P : Type*} [Field K] [Field M] [Field D] [Field P]
  [Algebra K M] [Algebra K D] [Algebra K P] [Algebra M P] [Algebra D P]
  [IsScalarTower K M P] [IsScalarTower K D P]
  [FiniteDimensional K M] [FiniteDimensional K D] [FiniteDimensional K P]
  [IsGalois K M] [IsGalois K D] [IsGalois K P]
  {ν r : ℕ}

/-- The product w in (140), before taking its relative trace. -/
def compositeCandidate (K : Type*) [Field K] [Algebra K M]
    (P : Type*) [Field P] [Algebra M P] [Algebra D P]
    (y : Fin ν → Mˣ) (x : Fin r → D) (t b : ℕ) : P :=
  algebraMap M P (normalReciprocal K (unitCandidate y t) b) *
    algebraMap D P (halfProduct x)

/-- A certificate for the actual two searches. The auxiliary extension
must have more than one automorphism, as d = 2h in D22. -/
def ShiftCertificate (K : Type*) [Field K] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (y : Fin ν → Mˣ) (t b : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ 1 + (Fintype.card (M ≃ₐ[K] M) - 1) * (ν - 1) ∧
  Function.Injective (fun σ : M ≃ₐ[K] M => σ (unitCandidate y t)) ∧
  b ≤ (Fintype.card (M ≃ₐ[K] M) - 1) ^ 2 ∧
  (b : M) - unitCandidate y t ≠ 0 ∧
  Algebra.trace K M (((b : M) - unitCandidate y t)⁻¹) ≠ 0 ∧
  NormalOne K (normalReciprocal K (unitCandidate y t) b)

theorem bounded_composite [CharZero M] [CharZero D]
    (A : ProductAction K M D P) (hd : 1 < Fintype.card (M ≃ₐ[K] M))
    (y : Fin ν → Mˣ) (hy : SeparatesUnits K y)
    (x : Fin r → D) (hx : ∀ i, x i ≠ 0)
    (e : (D ≃ₐ[K] D) ≃ (Fin r → Bool))
    (he : ∀ (σ : D ≃ₐ[K] D) i, σ (x i) = if e σ i then -x i else x i) :
    ∃ t b : ℕ, ShiftCertificate K y t b ∧
      NormalOne K (compositeCandidate K P y x t b) := by
  obtain ⟨t, ht, ht', hi⟩ := primitive_unit_search y hy
  obtain ⟨b, hb, hden, htr, hu, hli⟩ :=
    bounded_normal_reciprocal hd (unitCandidate y t) hi
  obtain ⟨hz, hiz⟩ := halfProduct_orbit x hx e he
  refine ⟨t, b, ⟨ht, ht', hi, hb, hden, htr, hu, hli⟩, ?_⟩
  exact product_orbit A (normalReciprocal K (unitCandidate y t) b) (halfProduct x) hu hz hli hiz

end Composite

section Decoder
variable {K F H V : Type*} [Field K] [Field F] [Algebra K F]
  [FiniteDimensional K F] [IsAbelianGalois K F]
  [Group H] [Fintype H] [Fintype (RayChar K F)]

/-- A single n and tolerance for all of the intermediate fields.
The field generator uses a, not the default normal basis. -/
def DecodesAt (D : RayData K F H V) (a : F) (s n : ℕ) : Prop :=
  ∃ ε : ℚ, ∃ c : Subgroup (RayChar K F) → ℚ,
    Windows (D.family.sample s n) ε c ∧
    ∀ (A : Subgroup (RayChar K F)) (z : ℝ),
      |z - D.family.sample s n A| ≤ (ε : ℝ) →
      (∀ B, |z - (c B : ℝ)| ≤ 2 * (ε : ℝ) ↔ B = A) ∧
      (∀ q : ℚ, |(q : ℝ) - z| < (ε : ℝ) / 2 →
        ∀ B, |q - c B| < 3 * ε ↔ B = A) ∧
      (∀ B, |z - (c B : ℝ)| ≤ 2 * (ε : ℝ) →
        IntermediateField.adjoin K
          ({algebraMap (rayField B) F (Algebra.trace (rayField B) F a)} : Set F) =
          rayField A) ∧ TraceOutput a (rayField A)

theorem decode_supplied_normal (D : RayData K F H V) (a : F) (ha : NormalOne K a)
    (s k : ℕ) : ∃ N : ℕ, k < N ∧ ∀ n ≥ N, DecodesAt D a s n := by
  obtain ⟨N, hN, hw⟩ := D.family.common_windows s k
  refine ⟨N, hN, ?_⟩
  intro n hn
  obtain ⟨ε, c, w⟩ := hw n hn
  refine ⟨ε, c, w, ?_⟩
  intro A z hz
  have ht := ha.descend (rayField A)
  refine ⟨fun B => w.decode hz, fun q hq B => w.rational_decode hz hq, ?_, ht⟩
  intro B hB
  have he : B = A := (w.decode hz).mp hB
  subst B
  exact ht.1

end Decoder

end HilbertXII.RayIdentification
end
