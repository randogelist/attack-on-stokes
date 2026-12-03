import PriorityBase.PeriodicCylinder
import PriorityBase.DimensionalAction
import PriorityBase.CriticalPath
import PriorityBase.PeriodicWindowGluing

/-! Periodic dimension equivalence from finite-horizon stability and Serrin
action bounds. Each higher-dimensional path starts at an actual cylinder over
a lower-dimensional datum. Each horizon may have its own bounds. -/
namespace PriorityBase.DimensionalAscent
open Set ModifiedNSE ModifiedNSE.AllDimensions PeriodicWindowGluing
open scoped ENNReal NNReal
noncomputable section

/-- All classical witnesses extending past H give the same cost on [0,H].
The supremum avoids selecting a solution when no witness exists. -/
def windowAction {d : ℕ} (ν : ℝ) (a : Physical.Field d) (H : ℝ) : ℝ≥0∞ :=
  sSup {z | ∃ T > H, ∃ u p, Periodic.ClassicalOn ν a u p T ∧ z = serrinAction H u}

theorem windowAction_eq {d : ℕ} {ν H T : ℝ} {a : Physical.Field (d+1)}
    {u : Physical.Velocity (d+1)} {p : Periodic.Pressure (d+1)}
    (hν : 0 ≤ ν) (hu : Periodic.ClassicalOn ν a u p T) (hT : H < T) :
    windowAction ν a H = serrinAction H u := by
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨S, hS, v, q, hv, rfl⟩
    exact (serrinAction_eq hν hv hu hS hT).le
  · exact le_sSup (show serrinAction H u ∈ {z | ∃ T > H, ∃ u p,
        Periodic.ClassicalOn ν a u p T ∧ z = serrinAction H u} from
      ⟨T, hT, u, p, hu, rfl⟩)

theorem windowAction_lt_top {d : ℕ} {ν H : ℝ} {a : Physical.Field (d+1)} (hν : 0 ≤ ν)
    (h : Beyond ν a H) : windowAction ν a H < ⊤ := by
  obtain ⟨T, hT, u, p, hu⟩ := h
  rw [windowAction_eq hν hu hT]
  exact serrinAction_lt_top hu hT

def segment {d : ℕ} (c a : Physical.Field d) (s : ℝ) : Physical.Field d :=
  (1-s) • c + s • a

/-- The two analytical inputs for an adjacent dimension step. The cost is
the native integral of the fourth power of the spatial L^(2D) norm. -/
def WindowTests (d : ℕ) (ν : ℝ) : Prop :=
  ∀ (a : PeriodicDatum (d+1)) (H : ℝ), 0 < H →
    ∃ c : PeriodicDatum d,
    let path := segment (PeriodicCylinder.liftField c.val) a.val
    (∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, Beyond ν (path s) H →
      ∀ t ∈ Icc (0:ℝ) 1,
        |t-s| < r * Real.exp (-(C * (windowAction ν (path s) H).toReal)) →
        Beyond ν (path t) H) ∧
    (∀ b ∈ Ioc (0:ℝ) 1, (∀ s ∈ Ico (0:ℝ) b, Beyond ν (path s) H) →
      ∃ M : ℝ≥0, ∀ ε > 0, ∃ s ∈ Ico (0:ℝ) b,
        b-s < ε ∧ windowAction ν (path s) H ≤ (M : ℝ≥0∞))

theorem nseB_succ_of_windows {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (tests : WindowTests d ν)
    (hd : NSE_B d ν) : NSE_B (d+1) ν := by
  intro a
  apply (regular_iff_windows hν).mpr
  intro H hH
  obtain ⟨c, ⟨r, C, hr, hC, step⟩, cofinal⟩ := tests a H hH
  let path := segment (PeriodicCylinder.liftField c.val) a.val
  have ha : path 1 = a.val := by simp [path, segment]
  have hc : path 0 = PeriodicCylinder.liftField c.val := by simp [path, segment]
  rw [← ha]
  apply CriticalPath.endpoint_of_cofinal_action (fun s => Beyond ν (path s) H)
    (fun s => C * (windowAction ν (path s) H).toReal) hr step
  · rw [hc]
    exact (regular_iff_windows hν).mp (PeriodicCylinder.regular_lift (hd c)) H hH
  · intro b hb hgood
    obtain ⟨M, bound⟩ := cofinal b hb hgood
    refine ⟨C * (M : ℝ), fun ε hε => ?_⟩
    obtain ⟨s, hs, gap, hM⟩ := bound ε hε
    exact ⟨s, hs, gap, mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (by simp) hM) hC.le⟩

/-- Descent is unconditional. Ascent needs the finite-window tests only for
the adjacent steps between the requested dimensions. -/
theorem nseB_iff_of_window_tests {k D : ℕ} {ν : ℝ} (hkD : k ≤ D) (hν : 0 ≤ ν)
    (tests : ∀ j, k ≤ j → j < D → WindowTests j ν) : NSE_B k ν ↔ NSE_B D ν := by
  refine ⟨?_, PeriodicCylinder.nseB_of_le hkD hν⟩
  intro hk
  induction hkD with
  | refl => exact hk
  | @step d h kd =>
    exact nseB_succ_of_windows hν (tests d h (Nat.lt_succ_self d))
      (kd (fun j hj hlt => tests j hj (Nat.lt_trans hlt (Nat.lt_succ_self d))))

/-- The squared high-frequency Sobolev charge has infinite cutoff liminf on
one finite integer horizon, for one admissible datum. -/
def HighFrequencyObstruction {d : ℕ} {ν : ℝ} (K : ℝ)
    (inputs : ∀ a : PeriodicDatum d, PeriodicInputs ν a) : Prop :=
  ∃ (a : PeriodicDatum d) (n : ℕ), Integrated.budgetLimit
    (fun N t => ENNReal.ofReal (DimensionalAction.highCharge K N ((inputs a).tower.coeff N t)))
    ((n : ℝ) + 1) = ⊤

theorem not_nseB_iff_high_obstruction {d : ℕ} (hd : 2 ≤ d) {ν K : ℝ}
    (hν : 0 < ν) (hK : 0 ≤ K) (inputs : ∀ a : PeriodicDatum d, PeriodicInputs ν a) :
    ¬ NSE_B d ν ↔ HighFrequencyObstruction K inputs := by
  classical
  have reg (a : PeriodicDatum d) := DimensionalAction.regular_iff_finite_high_action hd
    a.property (inputs a).front (inputs a).tower (inputs a).estimates (inputs a).approximation hν hK
  constructor
  · intro hn
    obtain ⟨a, ha⟩ := not_forall.mp hn
    obtain ⟨n, hn⟩ := not_forall.mp (fun h => ha ((reg a).mpr h))
    exact ⟨a, n, top_unique (not_lt.mp hn)⟩
  · rintro ⟨a, n, inf⟩ h
    exact ((reg a).mp (h a) n).ne inf

/-- Under the native per-datum analytical packages, only downward transfer
of high-frequency failure is needed. The low bands removed from the two
dimensions may be chosen independently. -/
theorem nseB_equivalence_iff_high_transfer {k D : ℕ} (hk : 2 ≤ k) (hle : k ≤ D)
    {ν K L : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (lo : ∀ a : PeriodicDatum k, PeriodicInputs ν a)
    (hi : ∀ a : PeriodicDatum D, PeriodicInputs ν a) :
    (NSE_B k ν ↔ NSE_B D ν) ↔
      (HighFrequencyObstruction L hi → HighFrequencyObstruction K lo) := by
  have low := not_nseB_iff_high_obstruction hk hν hK lo
  have high := not_nseB_iff_high_obstruction (hk.trans hle) hν hL hi
  constructor
  · intro equiv bad
    exact low.mp (fun good => high.mpr bad (equiv.mp good))
  · intro transfer
    refine ⟨?_, PeriodicCylinder.nseB_of_le hle hν.le⟩
    intro good
    by_contra bad
    exact low.mpr (transfer (high.mp bad)) good

end
end PriorityBase.DimensionalAscent
