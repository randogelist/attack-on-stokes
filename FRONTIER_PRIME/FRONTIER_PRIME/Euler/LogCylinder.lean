import FRONTIER_PRIME.Euler.LogCells

/-! Obtain the normalized transverse measure directly by uniqueness of Haar
measure. This also covers a singleton transverse space. -/
namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false
noncomputable section

variable {r c : ℕ} {ι κ G : Type} [Fintype ι] [Fintype κ]
  [AddGroup G] [AddAction G (LogSpace r c)]

def logCylinder (P : (ℝ × (ι → ℝ)) ≃L[ℝ] LogSpace r c) (S : Set (ι → ℝ)) :=
  (fun u => (P.symm u).2) ⁻¹' S

theorem logCylinder_fundamental
    (P : (ℝ × (ι → ℝ)) ≃L[ℝ] LogSpace r c)
    (b : Module.Basis κ ℝ (ι → ℝ))
    (e : G ≃ ↥(Submodule.span ℤ (Set.range b)))
    (ha : ∀ (g : G) (u : LogSpace r c), (P.symm (g +ᵥ u)).2 = e g +ᵥ (P.symm u).2) :
    IsAddFundamentalDomain G (logCylinder P (ZSpan.fundamentalDomain b)) volume := by
  refine IsAddFundamentalDomain.mk' ((ZSpan.fundamentalDomain_measurableSet b).preimage
    P.symm.continuous.snd.measurable).nullMeasurableSet ?_
  intro u
  obtain ⟨y,hy,hu⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (P.symm u).2
  refine ⟨e.symm y, ?_, ?_⟩
  · change (P.symm (e.symm y +ᵥ u)).2 ∈ ZSpan.fundamentalDomain b
    rw [ha, e.apply_symm_apply]
    exact hy
  intro g hg
  change (P.symm (g +ᵥ u)).2 ∈ ZSpan.fundamentalDomain b at hg
  rw [ha] at hg
  exact e.eq_symm_apply.mpr (hu (e g) hg)

theorem cylinder_measure
    (P : (ℝ × (ι → ℝ)) ≃L[ℝ] LogSpace r c)
    (S : Set (ι → ℝ)) (hS : MeasurableSet S) (hb : Bornology.IsBounded S) :
    ∃ ν : Measure (ι → ℝ), IsFiniteMeasure ν ∧
      MeasurePreserving P (volume.prod ν) (volume.restrict (logCylinder P S)) ∧
      ∃ c : NNReal, ν = c • (volume.restrict S) := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (ι → ℝ))) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  haveI : Measure.IsAddHaarMeasure (volume : Measure (LogSpace r c)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin r → ℝ)) (volume : Measure (Fin c → ℝ))
  haveI : Measure.IsAddHaarMeasure (Measure.map P volume) :=
    ContinuousLinearEquiv.isAddHaarMeasure_map P volume
  let c₀ := Measure.addHaarScalarFactor (volume : Measure (LogSpace r c)) (Measure.map P volume)
  let μ : Measure (ι → ℝ) := volume.restrict S
  haveI : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict S from rfl, Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  refine ⟨c₀ • μ, inferInstance, ⟨P.continuous.measurable, ?_⟩, c₀, rfl⟩
  have hp : (volume : Measure (LogSpace r c)) = c₀ • (Measure.map P volume) :=
    Measure.isAddLeftInvariant_eq_smul (volume : Measure (LogSpace r c)) (Measure.map P volume)
  have hs : MeasurableSet (logCylinder P S) := hS.preimage P.symm.continuous.snd.measurable
  have he : P ⁻¹' logCylinder P S = Set.univ ×ˢ S := by
    ext z
    simp [logCylinder]
  have hμ : (volume : Measure ℝ).prod μ =
      (volume : Measure (ℝ × (ι → ℝ))).restrict (Set.univ ×ˢ S) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [Measure.prod_smul_right, hμ, Measure.map_smul, ← he, ← Measure.restrict_map
    P.continuous.measurable hs, ← Measure.restrict_smul, ← hp]

end
end FrontierPrime.Expanded
