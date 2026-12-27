import FRONTIER10C.DMFieldCovers
import FRONTIER10C.DMExceptional

/-!
Field endpoints of DifferentialMeasure. This overlay keeps the original
generic theorems intact and supplies the covering and exceptional-set inputs.
-/
namespace FRONTIER10C.DTA
noncomputable section
open Filter MeasureTheory Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- All uncentered jet values at real algebraic inputs in (0,1). -/
def jetSeedSet : Set ℝ :=
  {z | ∃ (t : Point) (j : ℕ) (w : Path), value t.val (w,j) = z}

/-- The field containing every rational expression in these values,
including mixed expressions across different input points. -/
def commonJetField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ jetSeedSet

open CoverStage in
theorem common_stage_range (e : ℕ → CoverStage.Seed) (he : Function.Surjective e) :
    (↑commonJetField : Set ℝ) ⊆ ⋃ n, CoverStage.stages e n := by
  intro x hx
  change x ∈ IntermediateField.adjoin ℚ jetSeedSet at hx
  refine IntermediateField.adjoin_induction ℚ (p := fun y _ => y ∈ carrier e)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨t,j,w,rfl⟩
    exact mem_jet he t j w
  · intro q
    rw [eq_ratCast (algebraMap ℚ ℝ)]
    exact mem_rat he q
  · intro _ _ _ _ ha hb
    exact mem_sum ha hb
  · intro a _ ha
    by_cases hz : a = 0
    · rw [hz, inv_zero]
      simpa using mem_rat he 0
    · exact mem_inverse ha hz
  · intro _ _ _ _ ha hb
    exact mem_product ha hb

/-- Any law concentrated on the common field, including laws across
different specializations, uses the same sequence of frequencies. -/
theorem common_jet_fourier_blocks (H : ℕ → ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ n, q n ∣ q (n + 1)) ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ z ∂μ, z ∈ commonJetField) →
      ∀ j : ℕ → ℕ, (∀ n, j n ≤ H n) →
        Tendsto (fun n => ∫ z, fourierPhase (j n * q n) z ∂μ) atTop (𝓝 1) := by
  letI : Countable Point := CoverStage.countable_point
  letI : Nonempty CoverStage.Seed := ⟨.inl 0⟩
  obtain ⟨e,he⟩ := exists_surjective_nat CoverStage.Seed
  obtain ⟨q,hq,hd,h⟩ := fourier_blocks H (CoverStage.stage_fine e) (CoverStage.stage_mono e)
  refine ⟨q,hq,hd,?_⟩
  intro μ _ hμ
  exact h μ (hμ.mono (fun _ hz => common_stage_range e he hz))

/-- Original endpoint with FieldCovers discharged. -/
theorem specialized_fourier_blocks (H : ℕ → ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ n, q n ∣ q (n + 1)) ∧
      ∀ (t : Input) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ z ∂μ, z ∈ Set.range (ev t)) →
      ∀ j : ℕ → ℕ, (∀ n, j n ≤ H n) →
        Tendsto (fun n => ∫ z, fourierPhase (j n * q n) z ∂μ) atTop (𝓝 1) :=
  field_fourier_blocks field_covers H

/-- For a fixed countable coefficient field even the union of the bad sets
over all algebraic specializations is countable. -/
theorem countable_all_inputs (L : Type*) [Field L] [Algebra L ℝ] [Countable L] :
    (⋃ t : Input, {z : ℝ | z ∈ Set.range (ev t) ∧
      ¬ AlgebraicIndependent L (orbitAt t z)}).Countable := by
  letI : Countable Input := CoverStage.countable_input
  exact Set.countable_iUnion (fun t => countable_field_exceptions L t)

/-- The input may be selected after discarding a single null set.
Independence is asserted separately within each orbit. -/
theorem ae_all_input_orbits (L : Type*) [Field L] [Algebra L ℝ] [Countable L]
    (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ z ∂μ, ∀ t : Input, z ∈ Set.range (ev t) → AlgebraicIndependent L (orbitAt t z) := by
  classical
  filter_upwards [(countable_all_inputs L).ae_notMem μ] with z hz
  intro t ht
  by_contra hbad
  exact hz (Set.mem_iUnion.mpr ⟨t,ht,hbad⟩)

/-- Both field-specific hypotheses of the generic measure draft. For an
individual polynomial, the coefficient field may be the whole real field. -/
theorem differential_measure_field :
    FieldCovers ∧ ∀ (t : Input) (P : MvPolynomial TestIndex ℝ), P ≠ 0 →
      {z : ℝ | z ∈ Set.range (ev t) ∧ MvPolynomial.aeval (orbitAt t z) P = 0}.Countable :=
  ⟨field_covers,fun t P hp => countable_orbit_zeros t P hp⟩

end
end FRONTIER10C.DTA
