import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# WX-02. A uniform gap for a finite group character sum

A common lower bound b for every class weight can be removed before
estimating any nontrivial character sum. The lost mass is exactly
the group order times b. The bound also applies to a finite cutoff.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

theorem norm_character (χ : G →* ℂ) (g : G) : ‖χ g‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G) ?_ Fintype.card_ne_zero
  rw [← map_pow, pow_card_eq_one, map_one]

theorem character_sum {χ : G →* ℂ} (hχ : χ ≠ 1) : ∑ g, χ g = 0 := by
  have hex : ∃ g, χ g ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext fun g => h g)
  obtain ⟨a, ha⟩ := hex
  have h : χ a * (∑ g, χ g) = ∑ g, χ g := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft a) χ
  exact eq_zero_of_mul_eq_self_left ha h

def weighted (w : G → ℝ) (χ : G →* ℂ) : ℂ :=
  ∑ g, (w g : ℂ) * χ g

theorem weighted_trivial (w : G → ℝ) :
    weighted w 1 = ((∑ g, w g : ℝ) : ℂ) := by
  simp [weighted]

theorem weighted_gap {w : G → ℝ} {b : ℝ} (hw : ∀ g, b ≤ w g)
    {χ : G →* ℂ} (hχ : χ ≠ 1) :
    ‖weighted w χ‖ + (Fintype.card G : ℝ) * b ≤ ∑ g, w g := by
  have he : weighted w χ = ∑ g, (((w g - b : ℝ) : ℂ) * χ g) := by
    simp only [weighted, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, character_sum hχ, mul_zero, sub_zero]
  have h : ‖weighted w χ‖ ≤ ∑ g, (w g - b) := by
    rw [he]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [norm_mul, norm_character, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hw g))]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
  exact le_sub_iff_add_le.mp h

/-- The gap can be tested using a complex reading with a certified error.
Only a lower bound for the unperturbed modulus is needed. -/
theorem certified_lower {x y : ℂ} {e : ℝ} (he : ‖x - y‖ ≤ e) :
    ‖x‖ - e ≤ ‖y‖ := by
  have h := (norm_sub_norm_le x y).trans he
  linarith

/-- A second test works on the character table of an entire finite family.
Repeated rows count separately. -/
def traceTotal {ι : Type} [Fintype ι] (χ : ι → G →* ℂ) : ℂ :=
  ∑ g, ∑ i, χ i g

theorem traceTotal_eq {ι : Type} [Fintype ι] (χ : ι → G →* ℂ) :
    traceTotal χ =
      ((Finset.univ.filter fun i => χ i = 1).card : ℂ) * (Fintype.card G : ℂ) := by
  have h (i : ι) : (∑ g, χ i g) = if χ i = 1 then (Fintype.card G : ℂ) else 0 := by
    by_cases hi : χ i = 1
    · simp [hi]
    · rw [if_neg hi, character_sum hi]
  unfold traceTotal
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem traceTotal_ne_zero_iff {ι : Type} [Fintype ι] (χ : ι → G →* ℂ) :
    traceTotal χ ≠ 0 ↔ ∃ i, χ i = 1 := by
  rw [traceTotal_eq, mul_ne_zero_iff_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  simp [Finset.Nonempty]

#print axioms character_sum
#print axioms weighted_gap
#print axioms traceTotal_ne_zero_iff

end Secondgen.Admission.OddURH.WX02.ClassTest

end
