import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06ProbeImage
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Cells

/-!
# URH. Arithmetic inputs to the joint grid theorem

The character span permits an empty list. We isolate the resulting
equivalence and give a separate sufficient condition on fixed statistics.
All estimates use the same summatory sequence as the center identity.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter MeasureTheory LanglandsAssembly LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology CompactlySupported ComplexConjugate

/-- A zero-length expansion puts all of u in the remainder. -/
theorem characterSpan_of_small {u : ℕ → ℝ} (hu : Small u) : CharacterSpan u := by
  refine ⟨0, fun _ => u, fun _ => 0, u, fun i => Fin.elim0 i, hu, ?_⟩
  intro X
  simp

theorem characterPair_iff_twoReadings (cx : AHVRPNT_UNCONDITIONAL) (E : ℕ → ℂ) :
    CharacterPair E ↔ TwoReadings E := by
  constructor
  · intro h
    exact h.readings cx
  · intro h
    exact ⟨characterSpan_of_small h.1, Or.inl (characterSpan_of_small h.2)⟩

variable {S : AutomorphicData} {I : Set S.Datum} {P : PrimeCayleyContinuationInputs S}

/-- Preserve the witness M, both initial values and the actual Mellin match. -/
theorem residualCharacters_iff_twoReadings (cx : AHVRPNT_UNCONDITIONAL) :
    ResidualProbes P I CharacterPair ↔ ResidualProbes P I TwoReadings := by
  refine ⟨ResidualProbes.of_characters cx, ?_⟩
  intro h d hd
  obtain ⟨M, h0, h1, hm, ht⟩ := h d hd
  exact ⟨M, h0, h1, hm, (characterPair_iff_twoReadings cx _).mpr ht⟩

/-- The selected statistic is fixed before the integer cutoff varies.
Its own subpower bound suffices, even without reconstruction for all tests. -/
def MatchedStatistic (u : ℕ → ℝ) : Prop :=
  ∃ (q : ℕ) (χ : DirichletCharacter ℂ q) (f : TestFunction),
    CellMatch χ f u ∧ Small (fun X => primeStatistic χ X f)

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {f : TestFunction} {u : ℕ → ℝ}

theorem MatchedStatistic.of_limit (matchCell : CellMatch χ f u)
    {a : ℝ} (limit : Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 a)) :
    MatchedStatistic u :=
  ⟨q, χ, f, matchCell, Small.of_limit limit⟩

theorem MatchedStatistic.of_primitive [NeZero q] (cx : AHVRPNT_UNCONDITIONAL)
    (hp : χ.IsPrimitive) (matchCell : CellMatch χ f u) : MatchedStatistic u :=
  ⟨q, χ, f, matchCell, small_of_sharp (cx q χ hp) f⟩

theorem MatchedStatistic.small (h : MatchedStatistic u) : Small u := by
  obtain ⟨n, ψ, g, matchCell, stat⟩ := h
  have he : u = fun X => (-Real.pi) * primeStatistic ψ X g +
      (u X - (-Real.pi) * primeStatistic ψ X g) := by
    funext X
    ring
  rw [he]
  exact (stat.scale (-Real.pi)).add matchCell.error

/-- A real centered sequence only needs a single fixed statistic. -/
def MatchedReadings (E : ℕ → ℂ) : Prop :=
  MatchedStatistic (plusReading E) ∧
    (MatchedStatistic (minusReading E) ∨ ∀ n, (E n).im = 0)

theorem MatchedReadings.two {E : ℕ → ℂ} (h : MatchedReadings E) : TwoReadings E := by
  refine ⟨h.1.small, ?_⟩
  rcases h.2 with hm | realE
  · exact hm.small
  · have hc : ∀ n, E n = conj (E n) := by
      intro n
      apply Complex.ext <;> simp [realE]
    rw [← conjugate_reading hc]
    exact h.1.small

theorem residualReadings_of_cells
    (cells : ∀ d ∈ residualImage S I, EulerCenter S d ∧
      ∃ M : ℕ → ℂ, M 0 = 0 ∧ M 1 = 0 ∧ SampleCorrection S d M ∧
        MatchedReadings (centeredPrime S d M)) :
    ResidualProbes P I TwoReadings := by
  apply ResidualProbes.of_center
  intro d hd
  obtain ⟨e, M, h0, h1, corr, readings⟩ := cells d hd
  exact ⟨e, M, h0, h1, corr, readings.two⟩

end Secondgen.Admission.OddURH.WX06

end
