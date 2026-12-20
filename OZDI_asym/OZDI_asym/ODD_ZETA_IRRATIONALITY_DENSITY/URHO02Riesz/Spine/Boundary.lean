import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Line
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Horizontal

/-!
The completed function has no zero on the right edge. Away from the pole
the continued zeta function detects every zero. At one the entire cleared
function has value equal to the class number residue.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Filter NumberField Infrastructure WX02.ClassTest
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-- The limit along the real half-line identifies the value at one because
the cleared function is already entire. -/
theorem field_cleared_one (F : FieldCompletion K) :
    cleared (fun z => F.value (z + 1/2)) F.gamma 1 = (dedekindZeta_residue K : ℂ) := by
  let G := cleared (fun z => F.value (z + 1/2)) F.gamma
  have hw : Differentiable ℂ (fun z : ℂ => F.value (z + 1/2)) :=
    F.entire.comp (differentiable_id.add_const (1/2 : ℂ))
  have hg : Continuous G := (cleared_entire hw F.gamma).continuous
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hζ : Tendsto (fun r : ℝ => ((r : ℂ) - 1) * dedekindZeta K r)
      (𝓝[>] (1 : ℝ)) (𝓝 (dedekindZeta_residue K : ℂ)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hlim : Tendsto (fun r : ℝ => G r) (𝓝[>] (1 : ℝ))
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
    refine hζ.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
    have hr' : 1 < (r : ℂ).re := hr
    have hne : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro he
      rw [he, Complex.one_re] at hr'
      exact lt_irrefl _ hr')
    have he := F.continuation.euler_agreement r hr'
    change G r / ((r : ℂ) - 1) = dedekindZeta K r at he
    change ((r : ℂ) - 1) * dedekindZeta K r = G r
    rw [mul_comm]
    exact ((div_eq_iff hne).mp he).symm
  exact tendsto_nhds_unique ((hg.tendsto 1).comp ht) hlim

theorem boundary_free (F : FieldCompletion K) : BoundaryFree F := by
  intro s hs hv
  by_cases he : s = 1
  · subst s
    refine (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)) ?_
    rw [← field_cleared_one F]
    simp only [cleared, sub_add_cancel, hv, zero_mul, zero_div]
  · refine (continuation_boundary F.continuation hs he) ?_
    change cleared (fun z => F.value (z + 1/2)) F.gamma s / (s - 1) = 0
    simp only [cleared, sub_add_cancel, hv, zero_mul, zero_div]

end Secondgen.Admission.OddURH.O02Riesz

end
