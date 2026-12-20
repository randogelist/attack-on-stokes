import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PoleList
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The finite product removing the listed poles, with repetitions kept. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

namespace PoleList

def factor (B : PoleList) (s : ℂ) : ℂ := ∏ i, (s - B.loc i)

private theorem loc_sub_ne (B : PoleList) {s : ℂ} (hs : 1 < s.re) (i : Fin B.size) :
    s - B.loc i ≠ 0 :=
  sub_ne_zero.mpr (ne_of_apply_ne Complex.re ((B.bound i).trans_lt hs).ne')

theorem factor_ne (B : PoleList) {s : ℂ} (hs : 1 < s.re) : B.factor s ≠ 0 := by
  unfold factor
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => loc_sub_ne B hs i)

private theorem factor_insert {x : ℂ} (hx : x ≠ 0) (P L : ℂ) :
    x * P * (1 / x + L) = 1 * P + x * (P * L) := by
  rw [one_div, mul_add, mul_comm x P, mul_assoc P x x⁻¹, mul_inv_cancel₀ hx]
  ring

/-- Each index contributes one reciprocal, even when locations coincide. -/
theorem factor_hasDerivAt (B : PoleList) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt B.factor (B.factor s * B.polar s) s := by
  have aux (I : Finset (Fin B.size)) :
      HasDerivAt (fun z : ℂ => ∏ i ∈ I, (z - B.loc i))
        ((∏ i ∈ I, (s - B.loc i)) * ∑ i ∈ I, 1 / (s - B.loc i)) s := by
    induction I using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty, Finset.sum_empty, mul_zero] using
        (hasDerivAt_const s (1 : ℂ))
    | @insert i I hi ih =>
      have hlin : HasDerivAt (fun z : ℂ => z - B.loc i) 1 s :=
        (hasDerivAt_id' s).sub_const (B.loc i)
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      rw [factor_insert (loc_sub_ne B hs i)]
      exact hlin.mul ih
  exact aux Finset.univ

#print axioms factor_ne
#print axioms factor_hasDerivAt

end PoleList

end Secondgen.Admission.OddURH.WX06

end
