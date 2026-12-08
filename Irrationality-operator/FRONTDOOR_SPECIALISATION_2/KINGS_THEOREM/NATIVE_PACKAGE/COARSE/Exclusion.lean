import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.COARSE.Conditions

/-! Coarse conditional construction. All unresolved mathematics is explicit.
No native work pass is claimed by this source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- KX05: one real exceptional set serves the entire parameter range.
Only code admission and countable full-family exclusion are used. -/
theorem coarse_kx05_uniform (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hAdmission : CoarseCodeAdmission)
    (hFull : CoarseFullCodeIndependence K) :
    UniformAlgebraicIndependence K := by
  intro b hb
  obtain ⟨B, hB, hgood⟩ := hFull b hb
  let E : Set ℝ :=
    (fun c : FrontdoorCode b 1 => NumberTheory.Frontdoor.value b c.val) '' B
  have hE : E.Countable := hB.image _
  have hsub : E ⊆ NumberTheory.Frontdoor.H b 1 := by
    rintro x ⟨c, _, rfl⟩
    exact ⟨c.val, c.property, rfl⟩
  refine ⟨E, hE, hsub, ?_⟩
  intro σ hs ht c hc
  let d : FrontdoorCode b 1 :=
    ⟨c.val, hAdmission b σ hb hs ht c.val c.property⟩
  have hd : d ∉ B := by
    intro h
    apply hc
    exact ⟨d, h, rfl⟩
  have hAI := hgood d hd
  -- The original deformation depends only on the digit sequence.
  -- Transport changes its admissibility proof, not its readout.
  exact hAI

end NumberTheory.FrontdoorSpecialisation2.Kings
