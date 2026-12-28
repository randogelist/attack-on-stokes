import MMSMPhysical.TotalAction.Realize.Spine.Horizon

/-! BX40. A comparison strip from one scalar inequality, with no energy division. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace MMSMPhysical.TotalAction.Realize.R05

variable {d : ℕ} {ν E T k R : ℝ}

def zeroPairings (ν q z M : ℝ) : Pairings ν q 0 z 0 M where
  gradSquare := 0
  selfPair := 0
  bandPair := 0
  lowPair := 0
  advectHigh := 0
  lowLow := 0
  equation := by simp
  divergence := rfl
  support := rfl
  coercive := by simp
  selfEstimate := by simp
  bandEstimate := by simp
  lowEstimate := by simp

/-- All the charge is in the first shell. No comparison truncation is
identified with a physical frequency integral. -/
def singleShell (ν T : ℝ) (he : 0 ≤ E) (hr : 0 ≤ R)
    (cap : R ≤ (2 * k) ^ (d-1) * E) : Strip d ν E T k R where
  Y := fun i _ => if i = 0 then E else 0
  dY := fun _ _ => 0
  trunc := fun i => if i = 0 then 0 else R
  nn := by
    intro i _ _
    split
    · exact he
    · exact le_rfl
  energy := by simp
  masks := by
    intro i _ _
    cases i <;> simp [he]
  con := fun _ => continuousOn_const
  diff := fun _ _ _ => hasDerivAt_const _ _
  pairing := by
    intro j r _
    rw [if_neg (show j+1 ≠ 0 by omega)]
    exact zeroPairings _ _ _ _
  trunc_nonneg := by simp
  trunc_mono := by
    apply monotone_nat_of_le_succ
    intro i
    cases i <;> simp [hr]
  ball := by simp
  shell := by
    intro i
    cases i with
    | zero => simpa [frequency] using cap
    | succ i => simp
  exhaustion := by
    have h : Tendsto (fun _ : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [hn.ne']

/-- The bound must hold at each eligible time, including observations
before any chosen eventual horizon. -/
theorem strips_of_cap {f : ℝ → ℝ} (he : 0 ≤ E)
    (h : ∀ t, 0 < t → Eligible d ν E t →
      0 ≤ f t ∧ f t ≤ (2 * radius d ν t) ^ (d-1) * E) :
    Strips d ν E f := by
  intro t ht hel
  obtain ⟨hr, cap⟩ := h t ht hel
  exact ⟨singleShell ν t he hr cap⟩

end MMSMPhysical.TotalAction.Realize.R05
end
