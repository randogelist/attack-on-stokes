import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandProducts

/-! Separate analytic existence from the zero-location assertion in O03. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O03

open Filter LanglandsAssembly TheEndOfRH GrandReadout Infrastructure

variable {Z : ℂ → Prop} {G : LanglandsFamily}

/-- Matching any coefficient sequence with itself satisfies PrimeMatch. -/
theorem match_self (c : ℕ → ℂ) : WX01.PrimeMatch c c 2 := by
  refine ⟨?_, ?_, 0, le_rfl, ?_⟩
  · intro k h
    exact (h rfl).elim
  · exact Eventually.of_forall (fun _ _ _ _ _ => rfl)
  · intro p _ m _
    simp

/-- Under a line law the readout for strictly right-hand marks is empty.
Self-comparison of the empty character product handles the prime tests. -/
theorem right_of_line (line : ∀ s, Z s → s.re = (1 : ℝ) / 2) :
    RightBranch Z := by
  let T : Fin 0 → WX01.DirichletTwist := fun i => Fin.elim0 i
  refine ⟨CharacterPresentation.branch T, 0, T, ?_, match_self _⟩
  intro s hs hr
  exact (hr.ne (line s hs).symm).elim

theorem input_iff_line (a : GrandReadout.Completed Z) :
    Input a ↔ ∀ s, Z s → s.re = (1 : ℝ) / 2 :=
  ⟨fun h => h.line, fun h => Or.inl (Or.inr (Or.inl (right_of_line h)))⟩

/-- This predicate carries the analytic and Euler data, including the
exact marks of the pole-cleared function, with no line-law field. -/
def HasCompletions (G : LanglandsFamily) : Prop :=
  ∀ g, Nonempty (GrandReadout.Completed (G.nontrivialZero g))

theorem completions_of_data (d : GrandData G) : HasCompletions G := by
  intro g
  by_cases h : Nonempty (CharacterPresentation (G.nontrivialZero g))
  · obtain ⟨p⟩ := h
    exact ⟨p.object⟩
  · obtain ⟨a, _⟩ := d g h
    exact ⟨a⟩

theorem grand_of_completions (c : HasCompletions G) (rh : GRAND_RH G) :
    GrandData G := by
  intro g _
  obtain ⟨a⟩ := c g
  exact ⟨a, (input_iff_line a).mpr (rh g)⟩

theorem grand_iff (G : LanglandsFamily) :
    GrandData G ↔ HasCompletions G ∧ GRAND_RH G :=
  ⟨fun d => ⟨completions_of_data d, d.line⟩,
    fun h => grand_of_completions h.1 h.2⟩

theorem grand_iff_rh (c : HasCompletions G) :
    GrandData G ↔ GRAND_RH G :=
  ⟨fun d => d.line, grand_of_completions c⟩

namespace Scope

open scoped Topology

/-- An abstract line predicate can miss a limit point. This example
is a type check on the model, with no arithmetic interpretation. -/
def punctured : LanglandsFamily where
  Datum := Unit
  nontrivialZero := fun _ s => s.re = (1 : ℝ) / 2 ∧ s.im ≠ 0
  primeStatistic := fun _ _ _ => 0
  zeroStatistic := fun _ _ => 0

theorem punctured_rh : GRAND_RH punctured := fun _ _ h => h.1

theorem punctured_no_completions : ¬ HasCompletions punctured := by
  intro h
  obtain ⟨a⟩ := h ()
  let w : ℂ := ((1 / 2 : ℝ) : ℂ)
  let f : ℝ → ℂ := fun t => w + (t : ℂ) * Complex.I
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    simpa [f] using (ht.mul_const Complex.I).const_add w
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hz : Tendsto (a.value ∘ f) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp] with t ht'
    symm
    apply (a.marks (f t)).mp
    change (f t).re = (1 : ℝ) / 2 ∧ (f t).im ≠ 0
    simp [f, w, ht'.ne']
  have he : a.value w = 0 :=
    tendsto_nhds_unique ((a.entire.continuous.tendsto w).comp hf) hz
  have hne : w.im ≠ 0 := ((a.marks w).mpr he).2
  exact hne (by simp [w])

theorem punctured_no_data : ¬ GrandData punctured :=
  fun h => punctured_no_completions (completions_of_data h)

end Scope

end Secondgen.Admission.OddURH.O03

end
