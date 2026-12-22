import New.Selmer.RibetFirstOrder

/-!
Project the space of admissible annihilators onto the coefficient at the
full product of the tie variables. Its image is an O-submodule of L.
The vanishing of the determinant on the chosen locus is a separate condition.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace RHRed.AHVRSeven

section

variable {O L Y J : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype J]
  {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L)) (β : Y → L) {𝓧 : Set Y} (π : 𝓧)

/-- The coefficient at π of the full product. Lower terms vanish on all of 𝓧. -/
noncomputable def coefficientSpace : Submodule O L where
  carrier := {d | ∃ f : S, f.1 * (fun x ↦ MvPolynomial.C (β x)) ∈ 𝒥 ∧
    (∀ x : 𝓧, ∀ e < ∑ j : J, Finsupp.single j 1, (f.1 x).coeff e = 0) ∧
    (f.1 π).coeff (∑ j : J, Finsupp.single j 1) = d}
  zero_mem' := by
    refine ⟨0, ?_, ?_, ?_⟩
    · change (0 : Y → MvPolynomial J L) * _ ∈ 𝒥
      rw [zero_mul]
      exact 𝒥.zero_mem
    · intro x e _
      exact MvPolynomial.coeff_zero e
    · exact MvPolynomial.coeff_zero _
  add_mem' := by
    rintro a b ⟨f, hf, lf, ef⟩ ⟨g, hg, lg, eg⟩
    refine ⟨f + g, ?_, ?_, ?_⟩
    · change (f.1 + g.1) * _ ∈ 𝒥
      rw [add_mul]
      exact 𝒥.add_mem hf hg
    · intro x e he
      change MvPolynomial.coeff e (f.1 x + g.1 x) = 0
      rw [MvPolynomial.coeff_add, lf x e he, lg x e he, zero_add]
    · change MvPolynomial.coeff _ (f.1 π + g.1 π) = a + b
      rw [MvPolynomial.coeff_add, ef, eg]
  smul_mem' := by
    rintro a b ⟨f, hf, lf, ef⟩
    refine ⟨a • f, ?_, ?_, ?_⟩
    · change (a • f.1) * _ ∈ 𝒥
      rw [smul_mul_assoc, Algebra.smul_def]
      exact 𝒥.smul_mem (algebraMap O S a) hf
    · intro x e he
      change MvPolynomial.coeff e (a • f.1 x) = 0
      rw [MvPolynomial.coeff_smul, lf x e he, smul_zero]
    · change MvPolynomial.coeff _ (a • f.1 π) = a • b
      rw [MvPolynomial.coeff_smul, ef]

/-- Test the actual image. No assumption about attainment of a valuation
infimum in an algebraic closure is necessary. -/
def CoefficientCut (good : L → Prop) : Prop :=
  (fun x ↦ MvPolynomial.C (β x)) ∈ S ∧ (∀ x : 𝓧, β x = 0) ∧
    ∃ d ∈ coefficientSpace 𝒥 β π, good d

variable {𝒥 β π} {good : L → Prop}

theorem cut_of_term {d : L} (h : IsRibetElement 𝒥 β π d) (hd : good d) :
    CoefficientCut 𝒥 β π good := by
  obtain ⟨hs, f, hf, hl, he⟩ := h
  exact ⟨hs, fun x ↦ (hl x).1, d, ⟨f, hf, fun x ↦ (hl x).2, he⟩, hd⟩

theorem coefficientCut_iff :
    CoefficientCut 𝒥 β π good ↔ ∃ d, IsRibetElement 𝒥 β π d ∧ good d := by
  constructor
  · rintro ⟨hs, hβ, d, ⟨f, hf, hl, he⟩, hd⟩
    exact ⟨d, ⟨hs, f, hf, fun x ↦ ⟨hβ x, hl x⟩, he⟩, hd⟩
  · rintro ⟨d, h, hd⟩
    exact cut_of_term h hd

/-- Containment in the failure set rules out a witness, even if the
infimum equals the threshold. -/
theorem coefficientCut_iff_not_subset :
    CoefficientCut 𝒥 β π good ↔
      (fun x ↦ MvPolynomial.C (β x)) ∈ S ∧ (∀ x : 𝓧, β x = 0) ∧
      ¬ (coefficientSpace 𝒥 β π : Set L) ⊆ {d | ¬ good d} := by
  constructor
  · rintro ⟨hs, hβ, d, hd, hg⟩
    exact ⟨hs, hβ, fun h ↦ (h hd) hg⟩
  · rintro ⟨hs, hβ, hn⟩
    refine ⟨hs, hβ, ?_⟩
    by_contra he
    apply hn
    intro d hd h
    exact he ⟨d, hd, h⟩

end

end RHRed.AHVRSeven
