import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassGap
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

/-!
# WX-02. The Minkowski cutoff for ordinary ideal-class characters

One nonzero integral ideal of norm at most B occurs in each class.
Removing mass 1/B² from every class forces a loss of h/B² in modulus
for every nontrivial character, already in the finite sum through B.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Module NumberField NumberField.InfinitePlace Ideal Nat
open scoped nonZeroDivisors Real Classical

abbrev IntegralIdeal (K : Type) [Field K] [NumberField K] : Type := (Ideal (𝓞 K))⁰
abbrev ClassCharacter (K : Type) [Field K] [NumberField K] := ClassGroup (𝓞 K) →* ℂ

def minkowski (K : Type) [Field K] [NumberField K] : ℝ :=
  (4 / π) ^ nrComplexPlaces K *
    ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|)

def cutoff (K : Type) [Field K] [NumberField K] : ℕ := max 1 ⌊minkowski K⌋₊

def floorMass (K : Type) [Field K] [NumberField K] : ℝ := ((cutoff K : ℝ) ^ 2)⁻¹

def margin (K : Type) [Field K] [NumberField K] : ℝ := (classNumber K : ℝ) * floorMass K

variable {K : Type} [Field K] [NumberField K]

theorem cutoff_pos (K : Type) [Field K] [NumberField K] : 0 < cutoff K :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem margin_pos (K : Type) [Field K] [NumberField K] : 0 < margin K := by
  have hc := cutoff_pos K
  have hh := classNumber_pos K
  unfold margin floorMass
  positivity

def idealNorm (I : IntegralIdeal K) : ℕ := absNorm (I : Ideal (𝓞 K))

theorem idealNorm_pos (I : IntegralIdeal K) : 0 < idealNorm I := absNorm_pos_of_nonZeroDivisors I

def small (K : Type) [Field K] [NumberField K] (N : ℕ) : Finset (IntegralIdeal K) :=
  (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) N).toFinset

@[simp] theorem mem_small {I : IntegralIdeal K} {N : ℕ} : I ∈ small K N ↔ idealNorm I ≤ N :=
  (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) N).mem_toFinset

theorem representative (C : ClassGroup (𝓞 K)) :
    ∃ I ∈ small K (cutoff K), ClassGroup.mk0 I = C := by
  obtain ⟨I, hI, hn⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  have h : (idealNorm I : ℝ) ≤ minkowski K := hn
  have hb : idealNorm I ≤ ⌊minkowski K⌋₊ := (Nat.le_floor_iff' (idealNorm_pos I).ne').mpr h
  exact ⟨I, mem_small.mpr (hb.trans (le_max_right _ _)), hI⟩

def weight (I : IntegralIdeal K) : ℝ := ((idealNorm I : ℝ) ^ 2)⁻¹

theorem weight_pos (I : IntegralIdeal K) : 0 < weight I := by
  have h := idealNorm_pos I
  unfold weight
  positivity

def mass (F : Finset (IntegralIdeal K)) (C : ClassGroup (𝓞 K)) : ℝ :=
  ∑ I ∈ F with ClassGroup.mk0 I = C, weight I

theorem mass_ge {F : Finset (IntegralIdeal K)} (hF : small K (cutoff K) ⊆ F)
    (C : ClassGroup (𝓞 K)) : floorMass K ≤ mass F C := by
  obtain ⟨I, hI, hclass⟩ := representative C
  have hn : (idealNorm I : ℝ) ≤ (cutoff K : ℝ) := Nat.cast_le.mpr (mem_small.mp hI)
  have hp : 0 < (idealNorm I : ℝ) := Nat.cast_pos.mpr (idealNorm_pos I)
  calc
    floorMass K ≤ weight I :=
      inv_anti₀ (pow_pos hp 2) (pow_le_pow_left₀ hp.le hn 2)
    _ ≤ mass F C := Finset.single_le_sum (f := weight) (fun J _ => (weight_pos J).le)
      (Finset.mem_filter.mpr ⟨hF hI, hclass⟩)

def partialValue (F : Finset (IntegralIdeal K)) (χ : ClassCharacter K) : ℂ :=
  ∑ I ∈ F, (weight I : ℂ) * χ (ClassGroup.mk0 I)

def partialTotal (F : Finset (IntegralIdeal K)) : ℝ := ∑ I ∈ F, weight I

theorem by_class (F : Finset (IntegralIdeal K)) (χ : ClassCharacter K) :
    partialValue F χ = weighted (mass F) χ := by
  unfold partialValue weighted
  rw [← Finset.sum_fiberwise F (fun I : IntegralIdeal K => ClassGroup.mk0 I)]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [mass, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [(Finset.mem_filter.mp hI).2]

theorem total_by_class (F : Finset (IntegralIdeal K)) : partialTotal F = ∑ C, mass F C :=
  (Finset.sum_fiberwise F (fun I : IntegralIdeal K => ClassGroup.mk0 I) weight).symm

theorem trivial_value (F : Finset (IntegralIdeal K)) : partialValue F 1 = (partialTotal F : ℂ) := by
  rw [by_class, weighted_trivial, total_by_class]

theorem trivial_norm (F : Finset (IntegralIdeal K)) : ‖partialValue F 1‖ = partialTotal F := by
  rw [trivial_value, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (Finset.sum_nonneg fun I _ => (weight_pos I).le)

theorem partial_gap {F : Finset (IntegralIdeal K)} (hF : small K (cutoff K) ⊆ F)
    {χ : ClassCharacter K} (hχ : χ ≠ 1) :
    ‖partialValue F χ‖ + margin K ≤ partialTotal F := by
  rw [by_class, total_by_class]
  exact weighted_gap (mass_ge hF) hχ

theorem partial_iff {F : Finset (IntegralIdeal K)} (hF : small K (cutoff K) ⊆ F) (χ : ClassCharacter K) :
    partialTotal F < ‖partialValue F χ‖ + margin K ↔ χ = 1 := by
  constructor
  · intro h
    by_contra hn
    exact h.not_ge (partial_gap hF hn)
  · rintro rfl
    rw [trivial_norm]
    exact lt_add_of_pos_right _ (margin_pos K)

/-- A finite certificate with no tail estimate. The same positive margin
continues to work for any longer prefix. -/
theorem finite_iff {N : ℕ} (hN : cutoff K ≤ N) (χ : ClassCharacter K) :
    partialTotal (small K N) < ‖partialValue (small K N) χ‖ + margin K ↔ χ = 1 :=
  partial_iff (fun _ hi => mem_small.mpr ((mem_small.mp hi).trans hN)) χ

theorem certified_finite {N : ℕ} (hN : cutoff K ≤ N) {χ : ClassCharacter K}
    {x : ℂ} {e : ℝ} (he : ‖x - partialValue (small K N) χ‖ ≤ e)
    (ht : partialTotal (small K N) + e < ‖x‖ + margin K) : χ = 1 := by
  apply (finite_iff hN χ).mp
  linarith [certified_lower he]

#print axioms representative
#print axioms partial_gap
#print axioms finite_iff
#print axioms certified_finite

end Secondgen.Admission.OddURH.WX02.ClassTest

end
