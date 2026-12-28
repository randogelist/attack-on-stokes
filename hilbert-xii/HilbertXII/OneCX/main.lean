import HilbertXII.OneCX.Spine.Leading
import HilbertXII.OneCX.Spine.Recovery
import HilbertXII.OneCX.Spine.Descent
import HilbertXII.OneCX.Spine.Cofinal

/-!
# Hilbert XII, BX84–BX88

One conjectural input, equation (66). The arithmetic realization of the
listed data is still required. In particular this file does not create
Hecke characters or the associated extensions starting with a modulus.
-/

noncomputable section
namespace HilbertXII.RayIdentification

open Filter
open scoped Topology

variable {K M D P Ω : Type*} [Field K] [Field M] [Field D] [Field P] [Field Ω]
  [Algebra K M] [Algebra K D] [Algebra K P] [Algebra M P] [Algebra D P]
  [IsScalarTower K M P] [IsScalarTower K D P]
  [FiniteDimensional K M] [FiniteDimensional K D] [FiniteDimensional K P]
  [IsGalois K M] [IsGalois K D] [IsAbelianGalois K P]
  [CharZero M] [CharZero D]
  {n ν r : ℕ} {H V : Type*} [Group H] [Fintype H]

/-- Equations (140) and (141) with one and the same sampling index for
the formal tensor and the label. F is the intermediate field obtained
from the chosen subgroup. -/
def FullRayOutput (F : IntermediateField K P) [Fintype (RayChar K F)]
    (L : RayData K F H V) (s k : ℕ) (T : LogComparison n)
    (Q : MvPolynomial (Fin n) ℚ) (w : P) : Prop :=
  let a := Algebra.trace F P w
  TraceOutput w F ∧
  algebraMap F P a = (∑ σ : P ≃ₐ[F] P, σ w) ∧
  NormalOne K a ∧
  Function.Bijective (rayField (K := K) (F := F)) ∧
  (∀ E : IntermediateField K F, TraceOutput a E) ∧
  ∃ δ : ℚ, 0 < δ ∧ ∃ N : ℕ, k < N ∧ ∀ j ≥ N,
    (∀ Q' ∈ T.candidates,
      |logValue T.units Q' - L.family.sample s j ⊤| ≤ (δ : ℝ) ↔ Q' = Q) ∧
    DecodesAt L a s j

/-- BX88. The element used for trace descent is computed from y, t, b
and the sign factors. No normal element is an input. T and the witnesses
of (137), the field and sign actions, and local leading terms are inputs.
A separate theorem adjoin_cofinal_generators handles (142). -/
theorem near_zero_trace_of_log_data
    (cx : CX_H12_LOG)
    (J : Subgroup (P ≃ₐ[K] P))
    [Fintype (RayChar K (IntermediateField.fixedField J))]
    (L : RayData K (IntermediateField.fixedField J) H V)
    (s k h : ℕ) (T : LogComparison n)
    (hh : h = Fintype.card (RayChar K (IntermediateField.fixedField J)))
    (hdeg : T.degree = 2 * s * h) (hν : ν = s * h)
    (hd : Fintype.card (M ≃ₐ[K] M) = 2 * h)
    (leading : LeadingData L.family s T.Z)
    (R : InertiaRows T M Ω ν) (U : UnitCoordinates (M := M) K ν)
    (hpres : R.Presented U)
    (A : ProductAction K M D P)
    (x : Fin r → D) (hx : ∀ i, x i ≠ 0)
    (e : (D ≃ₐ[K] D) ≃ (Fin r → Bool))
    (he : ∀ (σ : D ≃ₐ[K] D) i, σ (x i) = if e σ i then -x i else x i) :
    ∃ Q : MvPolynomial (Fin n) ℚ, T.Fits Q ∧ Q.IsHomogeneous (2 * s * h) ∧
      ∃ y : Fin ν → Mˣ, R.Lifts Q y ∧
        ∃ t b : ℕ, t ≤ 1 + (2 * h - 1) * (s * h - 1) ∧
          b ≤ (2 * h - 1) ^ 2 ∧ ShiftCertificate K y t b ∧
          FullRayOutput (IntermediateField.fixedField J) L s k T Q
            (compositeCandidate K P y x t b) := by
  classical
  have hhpos : 0 < h := by
    rw [hh]
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard : 1 < Fintype.card (M ≃ₐ[K] M) := by omega
  obtain ⟨Q, hQ, y, hy, hsep, δ, hδ, hsample⟩ :=
    R.recover_near U cx hpres _ leading.full_limit
  have hhom := T.homogeneous Q hQ.1
  rw [hdeg] at hhom
  obtain ⟨t, b, hs, hw⟩ := bounded_composite A hcard y hsep x hx e he
  have ht := hs.2.1
  have hb := hs.2.2.2.1
  rw [hd, hν] at ht
  rw [hd] at hb
  refine ⟨Q, hQ, hhom, y, hy, t, b, ht, hb, hs, ?_⟩
  let F := IntermediateField.fixedField J
  let w := compositeCandidate K P y x t b
  let a := Algebra.trace F P w
  have hF : TraceOutput w F := hw.descend F
  have ha : NormalOne K a := hF.normal
  obtain ⟨N₁, hN₁, hwindows⟩ := decode_supplied_normal L a ha s k
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hsample
  refine ⟨hF, trace_eq_sum_automorphisms w, ha, rayField_bijective K F,
    (fun E => ha.descend E), δ, hδ, max N₁ N₂, lt_of_lt_of_le hN₁ (le_max_left _ _), ?_⟩
  intro j hj
  exact ⟨hN₂ j ((le_max_right _ _).trans hj), hwindows j ((le_max_left _ _).trans hj)⟩

end HilbertXII.RayIdentification
end
