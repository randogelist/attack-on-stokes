import Ramanujanse.T3SparseGeneratorDefect.Spine.Model

/-! Quantitative estimates for the infimum of uniform relative errors. -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace T3SparseGeneratorDefect

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ν : ℝ}

theorem relative_error_window {d q r : ℝ} (hq : 0 < q) :
    |1 + d / q| ≤ r ↔ (-1 - r) * q ≤ d ∧ d ≤ (r - 1) * q := by
  rw [abs_le, ← le_div_iff₀ hq, ← div_le_iff₀ hq]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

namespace Model

variable (D : Model H X ν)

theorem defect_le_row (V : Potential H) : D.defect ≤ D.rowLoss V :=
  iInf_le D.rowLoss V

theorem defect_le_one : D.defect ≤ 1 := by
  refine (D.defect_le_row zeroPotential).trans ?_
  unfold rowLoss
  refine iSup_le fun b => ?_
  simp [error, D.zero_slope]

theorem exact_row_zero {V : Potential H} (h : D.Exact V) : D.rowLoss V = 0 := by
  apply nonpos_iff_eq_zero.mp
  unfold rowLoss
  refine iSup_le fun b => ?_
  simp [error, h b, neg_div, div_self (D.q_probe_pos b).ne']

theorem defect_of_exact (h : CX_T3_SPARSE_GENERATOR D) : D.defect = 0 := by
  obtain ⟨V, hV⟩ := h
  apply nonpos_iff_eq_zero.mp
  exact (D.defect_le_row V).trans_eq (D.exact_row_zero hV)

theorem exact_coercive {V : Potential H} (h : D.Exact V) : D.Coercive V 1 := by
  intro b
  simp [h b]

/-- Every row strictly below one gives a single positive margin for all probes. -/
theorem coercive_of_row_lt_one {V : Potential H} (h : D.rowLoss V < 1) :
    ∃ c : ℝ, 0 < c ∧ D.Coercive V c := by
  have hfin : D.rowLoss V ≠ ⊤ := ne_of_lt (h.trans ENNReal.one_lt_top)
  have hr : (D.rowLoss V).toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).2 h
  refine ⟨1 - (D.rowLoss V).toReal, sub_pos.mpr hr, ?_⟩
  intro b
  have hb : ENNReal.ofReal (D.error V b) ≤ D.rowLoss V :=
    le_iSup (fun i : D.seeds => ENNReal.ofReal (D.error V i)) b
  have hw := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hb
  unfold error at hw
  rw [neg_sub]
  exact ((relative_error_window (D.q_probe_pos b)).mp hw).2

/-- No minimizing functional is postulated. -/
theorem coercive_of_defect_lt_one (h : D.defect < 1) :
    ∃ V : Potential H, ∃ c : ℝ, 0 < c ∧ D.Coercive V c := by
  unfold defect at h
  obtain ⟨V, hV⟩ := iInf_lt_iff.mp h
  exact ⟨V, D.coercive_of_row_lt_one hV⟩

theorem defect_one_of_rows (h : ∀ V : Potential H, 1 ≤ D.rowLoss V) :
    D.defect = 1 :=
  le_antisymm D.defect_le_one (le_iInf h)

end Model

end T3SparseGeneratorDefect

end
