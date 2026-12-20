import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Fields

/-!
# O02. From the literal Dedekind zero law to centered completion roots

The open-strip law applies after excluding both edges of the closed strip.
The functional equation transports the right-edge hypothesis to the left.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Infrastructure LanglandsAssembly TheEndOfRH WX02.ClassTest

variable {K : Type} [Field K] [NumberField K]

def BoundaryFree (F : FieldCompletion K) : Prop :=
  ∀ s : ℂ, s.re = 1 → F.value s ≠ 0

theorem field_root_line (F : FieldCompletion K) (h : BoundaryFree F)
    (rh : TheEndOfRH.DedekindFieldRH K) (i : F.object.completion.Root) :
    (1/2 + i.val : ℂ).re = 1/2 := by
  let s : ℂ := 1/2 + i.val
  have hv : F.value s = 0 := by
    have hc : F.object.centered i.val = 0 := i.property
    rw [GrandReadout.Completed.centered, div_eq_zero_iff, or_iff_left F.object.at_three] at hc
    exact hc
  have hl : -i.val.re ≤ 1/2 :=
    F.object.completion.strip _ (F.object.completion.fe.reflect i.property)
  have hr : i.val.re ≤ 1/2 := F.object.completion.strip _ i.property
  have hs : s.re = 1/2 + i.val.re := by norm_num [s]
  have hright : s.re ≠ 1 := fun he => h s he hv
  have hleft : s.re ≠ 0 := by
    intro he
    have hb : (1 - star s).re = 1 := by
      rw [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re, he, sub_zero]
    obtain ⟨ε, _, hfe⟩ := F.equation
    exact h (1 - star s) hb (by rw [hfe s, hv, star_zero, mul_zero])
  have hstrip : InCriticalStrip s :=
    ⟨lt_of_le_of_ne (by linarith only [hs, hl]) hleft.symm,
      lt_of_le_of_ne (by linarith only [hs, hr]) hright⟩
  refine rh.2 F.continuation s hstrip ?_
  change cleared (fun z => F.value (z + 1/2)) F.gamma s / (s - 1) = 0
  simp only [cleared, sub_add_cancel, hv, zero_mul, zero_div]

end Secondgen.Admission.OddURH.O02Riesz

end
