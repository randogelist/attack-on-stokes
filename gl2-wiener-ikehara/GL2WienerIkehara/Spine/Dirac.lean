import TheEndOfRH.GL2PairingData.Spine.Tauberian

/-! BX04e. A fixed positive dilation realizes the existing smoothing interface. -/

set_option autoImplicit false

namespace GL2WienerIkehara

open GL2Improvement.Boundary GL2PairingData Filter MeasureTheory
open scoped Topology

/-- The kernel fields only ask for concentration and convergence.
The point mass at the left endpoint works for every positive tolerance. -/
theorem smoothing_of_limit {c : ℕ → ℝ} {m : ℝ}
    (hlim : Tendsto (partialMean c) atTop (𝓝 m)) : Tauberian.Smoothing c m := by
  intro a b ε ha hab hε
  have hmem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hout : a ∉ (Set.Icc a b)ᶜ := fun h => h hmem
  refine ⟨{
    μ := Measure.dirac a
    prob := inferInstance
    near := ?_
    far := ?_
    integrable := ?_
    smooth := ?_ }⟩
  · rw [measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]
    exact sub_le_self _ hε.le
  · rw [measureReal_def, Measure.dirac_apply, Set.indicator_of_notMem hout,
      ENNReal.toReal_zero]
    exact hε.le
  · intro X _
    exact integrable_dirac (by simp)
  · have havg : Tauberian.average c (Measure.dirac a) =
        fun X : ℝ => partialMean c (X * a) := by
      funext X
      exact integral_dirac (fun u : ℝ => partialMean c (X * u)) a
    have hscale : Tendsto (fun X : ℝ => X * a) atTop atTop :=
      tendsto_id.atTop_mul_const ha
    rw [havg]
    exact hlim.comp hscale

theorem smoothing_of_wiener (wi : WienerIkehara) : SmoothingInput := by
  intro c H m hc hexp hm horigin hother
  exact smoothing_of_limit (wi c H m hc hexp hm horigin hother)

theorem smoothing_iff_wiener : SmoothingInput ↔ WienerIkehara :=
  ⟨GL2PairingData.BX04, smoothing_of_wiener⟩

end GL2WienerIkehara
