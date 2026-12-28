import MMSMPhysical.TotalAction.Spine.Native

/-!
MMSM total action. Native candidate for the conditional preindex r5.
The high-dimensional target takes the original fixed-law CX and an
explicit analytic realization. No worker result is encoded here.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction
open Native CXCore

/-- Either analytic construction suffices in d ≥ 5. -/
def Realization (i : MMSM.Case) (ν : MMSM.RealViscosity) : Prop :=
  ShellInput i ν ∨ (∀ a : Data i, ∃ E, Nonempty (EnergyInput i ν a E))

theorem realized (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (hd : 5 ≤ i.1.val) (s : Realization i ν) : Tight i ν :=
  s.elim (tight_of_shells i ν (by omega)) (tight_of_energy i ν hd)

/-- (41) and the deterministic part of (50). -/
theorem deterministic (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (hd : 5 ≤ i.1.val) (s : Realization i ν) :
    escaping i ν = ∅ ∧ (∀ a, J i ν a < ⊤ ↔ duration i ν a = ⊤) ∧
    finiteSet i ν = (pw.selected i ν).admitted := by
  have p := realized i ν hd s
  exact ⟨no_escape i ν p, pathwise i ν p, finite_eq_trace i ν p⟩

/-- (51). This version consumes only the fixed cell of quantum exclusion. -/
theorem at_viscosity (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (hd : 5 ≤ i.1.val) (s : Realization i ν)
    (cx : ZeroDefect (selectedLaw i) (windows i ν)) :
    selectedLaw i {a | J i ν a = ⊤} = 0 ∧
    MeasurableSet (finiteSet i ν) ∧ selectedLaw i (finiteSet i ν) = 1 := by
  have p := realized i ν hd s
  exact ⟨(cell_iff_null i ν p).mp cx, finite_measurable i ν p,
    (cell_iff_full i ν p).mp cx⟩

/-- Requested endpoint for all d ≥ 5 and both registered domains.
The universal viscosity quantifier precedes the measured event. -/
theorem main
    (s : ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν, Realization i ν)
    (cx : CX_quantum_exclusion Data (law WholeThree.coupledLaws)
      (profile LocalNative.Deterministic.PW.analysis.nativeFlows)) :
    ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν : MMSM.RealViscosity,
      law WholeThree.coupledLaws i {a | J i ν a = ⊤} = 0 ∧
      law WholeThree.coupledLaws i {a | J i ν a < ⊤} = 1 := by
  intro i hd ν
  have h := at_viscosity i ν hd (s i hd ν) (cx i ν)
  exact ⟨h.1, h.2.2⟩

/-- Frequency-only specialization. No weighted path or mixed product
estimate is required for this declaration. -/
theorem from_bands
    (bands : ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν, BandInput i ν)
    (cx : CX01) (i : MMSM.Case) (hd : 5 ≤ i.1.val) (ν : MMSM.RealViscosity) :
    escaping i ν = ∅ ∧ selectedLaw i {a | J i ν a = ⊤} = 0 ∧
    selectedLaw i (finiteSet i ν) = 1 := by
  have p := tight_of_shells i ν (by omega) (shells_of_bands i ν (bands i hd ν))
  exact ⟨no_escape i ν p, (cell_iff_null i ν p).mp (cx i ν),
    (cell_iff_full i ν p).mp (cx i ν)⟩

/-- Reverse implication of (52) in null-event form. No analytic input. -/
theorem cx_of_null (h : ∀ i ν, selectedLaw i {a | J i ν a = ⊤} = 0) : CX01 :=
  fun i ν => total_null_implies_cell i ν (h i ν)

/-- Optional extension to the full family. Dimension two uses the
separate finite-window energy inequality of BX16. -/
def EnergyTwo (i : MMSM.Case) (ν : MMSM.RealViscosity) : Prop :=
  ∀ a : Data i, duration i ν a = ⊤ →
    ∃ E : ℝ, ∀ n : ℕ, ∃ e : ℝ,
      windows i ν n a ≤ ENNReal.ofReal ((E ^ 2 - e ^ 2) / (4 * ν.val ^ 4))

theorem tight_two (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (h : EnergyTwo i ν) : Tight i ν := by
  intro a ha
  obtain ⟨E, hE⟩ := h a ha
  unfold J
  apply finite_total_of_bound (B := ENNReal.ofReal (E ^ 2 / (4 * ν.val ^ 4)))
    ENNReal.ofReal_lt_top
  intro n
  obtain ⟨e, he⟩ := hE n
  exact he.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg e)) (by positivity)))

structure AllDimensions : Prop where
  two : ∀ i : MMSM.Case, i.1.val = 2 → ∀ ν, EnergyTwo i ν
  low : ∀ i : MMSM.Case, 3 ≤ i.1.val → i.1.val ≤ 4 → ∀ ν, ShellInput i ν
  high : ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν, Realization i ν

theorem AllDimensions.tight (s : AllDimensions) (i : MMSM.Case)
    (ν : MMSM.RealViscosity) : Tight i ν := by
  have hd : 2 ≤ i.1.val := i.1.property
  by_cases h : 5 ≤ i.1.val
  · exact realized i ν h (s.high i h ν)
  by_cases k : 3 ≤ i.1.val
  · exact tight_of_shells i ν k (s.low i k (by omega) ν)
  exact tight_two i ν (s.two i (by omega) ν)

/-- (52) with each deterministic input exposed in AllDimensions. -/
theorem equivalence (s : AllDimensions) :
    CX01 ↔ ∀ i ν, selectedLaw i (finiteSet i ν) = 1 :=
  forall_congr' fun i => forall_congr' fun ν => cell_iff_full i ν (s.tight i ν)

/-- A countable list may share its conull set. -/
theorem simultaneous (s : AllDimensions) (cx : CX01) (i : MMSM.Case)
    (v : ℕ → MMSM.RealViscosity) :
    ∀ᵐ a ∂selectedLaw i, ∀ j, J i (v j) a < ⊤ := by
  apply ae_all_iff.mpr
  intro j
  rw [ae_iff]
  change selectedLaw i {a | ¬ J i (v j) a < ⊤} = 0
  simp only [not_lt, top_le_iff]
  exact (cell_iff_null i (v j) (s.tight i (v j))).mp (cx i (v j))

end MMSMPhysical.TotalAction
end
