import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Control
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# WX-05. Polynomial corrections in the exterior

Every root of D has real part at most one. This gives a uniform
estimate for the reciprocal on the whole exterior, including its edge.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

namespace Controlled

theorem linear_product (S : Multiset ℂ) :
    Controlled (fun s : ℂ => (S.map (s - ·)).prod) := by
  induction S using Multiset.induction_on with
  | empty => simpa using constant 1
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (linear a).mul ih

theorem polynomial (P : Polynomial ℂ) : Controlled (fun s => P.eval s) := by
  simp only [(IsAlgClosed.splits P).eval_eq_prod_roots]
  exact (constant P.leadingCoeff).mul (linear_product P.roots)

theorem product_lower {s : ℂ} (hs : 2 ≤ s.re) (S : Multiset ℂ)
    (h : ∀ a ∈ S, a.re ≤ 1) : 1 ≤ ‖(S.map (s - ·)).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hu := Complex.re_le_norm (s - a)
    rw [Complex.sub_re] at hu
    have hl := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact (show 1 ≤ ‖s - a‖ by linarith).trans (le_mul_of_one_le_right (norm_nonneg _) hl)

theorem reciprocal (D : Polynomial ℂ) (h : ∀ z ∈ D.roots, z.re ≤ 1) :
    Controlled (fun s => (D.eval s)⁻¹) := by
  refine (constant D.leadingCoeff⁻¹).of_le fun s hs => ?_
  change ‖(D.eval s)⁻¹‖ ≤ ‖D.leadingCoeff⁻¹‖
  rw [(IsAlgClosed.splits D).eval_eq_prod_roots, norm_inv, norm_mul, norm_inv, mul_inv]
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (product_lower hs D.roots h))

end Controlled

namespace RightData

variable {H : StripLFamily} {m : H.Object} (B : RightData H m)

theorem outer_of_factor (hf : Controlled B.F) : ∃ k : ℕ, B.Outer k := by
  have hd : Controlled (fun s => (B.D.eval s)⁻¹) := by
    refine Controlled.reciprocal B.D fun z hz => ?_
    by_cases hp : 0 < z.re
    · exact (B.roots z hp (Polynomial.isRoot_of_mem_roots hz)).le
    · linarith
  have h : Controlled B.prefactor := by
    unfold prefactor den
    simp only [div_eq_mul_inv]
    exact hf.mul ((Controlled.polynomial B.arithmetic.data.pole).mul hd)
  exact h.integer

end RightData

end Secondgen.Admission.OddURH.WX05

end
