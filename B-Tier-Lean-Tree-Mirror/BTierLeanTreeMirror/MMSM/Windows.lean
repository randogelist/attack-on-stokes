import BTierLeanTreeMirror.MMSM.Core

/-!
# Finite-window MMSM route

Finite certificate sections exhaust each admitted horizon.  Full mass on every
horizon, together with a null gap from all compatible windows to the selected
global trace image, closes one MMSM cell.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v w

/-- Finite-horizon witness spaces with trace-preserving shortening. -/
structure Windows (D : Type u) where
  Witness : Nat → Type v
  trace : ∀ n, Witness n → D
  shorten : ∀ {m n}, m ≤ n → ∀ ⦃a : D⦄,
    (∃ w, trace n w = a) → ∃ w, trace m w = a

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

def HasTrace (n : Nat) (a : D) : Prop := ∃ w, W.trace n w = a

def admitted (n : Nat) : Set D := Set.range (W.trace n)

def allAdmitted : Set D := ⋂ n, W.admitted n

theorem admitted_antitone : Antitone W.admitted :=
  fun _ _ hmn _ ha => W.shorten hmn ha

/-- Exact selected realization of every compatible common trace. -/
structure Realization {G : Type w} (globalTrace : G → D) : Prop where
  atWindow : ∀ g n, W.HasTrace n (globalTrace g)
  realize : ∀ a, (∀ n, W.HasTrace n a) → ∃ g, globalTrace g = a

variable {G : Type w} {globalTrace : G → D}

theorem range_global_eq_allAdmitted (R : W.Realization globalTrace) :
    Set.range globalTrace = W.allAdmitted := by
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    exact Set.mem_iInter.mpr (fun n => R.atWindow g n)
  · intro ha
    exact R.realize a (fun n => Set.mem_iInter.mp ha n)

end Windows

/-- A raw witness realizes a datum within a finite certificate budget. -/
def traceWithin {W : Type u} {D : Type v}
    (read : W → D) (cost : W → Nat) (budget : Nat) (datum : D) : Prop :=
  ∃ w, read w = datum ∧ cost w ≤ budget

theorem traceWithin_mono {W : Type u} {D : Type v}
    {read : W → D} {cost : W → Nat} {i j : Nat} {datum : D}
    (hij : i ≤ j) :
    traceWithin read cost i datum → traceWithin read cost j datum :=
  fun ⟨w, hw, hi⟩ => ⟨w, hw, Nat.le_trans hi hij⟩

namespace TraceSections

variable {D : Type u} (W : Windows.{u,v} D)

abbrev Cost := ∀ m, W.Witness m → Nat

def within (c : Cost W) (m k : Nat) (a : D) : Prop :=
  traceWithin (W.trace m) (c m) k a

theorem mono (c : Cost W) (m : Nat) {i j : Nat}
    (hij : i ≤ j) {a : D} :
    within W c m i a → within W c m j a :=
  fun h => traceWithin_mono hij h

/-- Among all witnesses with one trace, choose one of least natural cost. -/
theorem least_cost (c : Cost W) (m : Nat) {a : D} (ha : W.HasTrace m a) :
    ∃ w, W.trace m w = a ∧ ∀ k, within W c m k a ↔ c m w ≤ k := by
  let occurs (k : Nat) := ∃ w, W.trace m w = a ∧ c m w = k
  have least (k : Nat) : occurs k → ∃ j, occurs j ∧ ∀ l, occurs l → j ≤ l := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases earlier : ∃ l, l < k ∧ occurs l
      · obtain ⟨l, hlt, hl⟩ := earlier
        exact ih l hlt hl
      · exact ⟨k, hk, fun l hl =>
          Nat.le_of_not_lt (fun hlt => earlier ⟨l, hlt, hl⟩)⟩
  obtain ⟨v0, hv0⟩ := ha
  obtain ⟨j, ⟨w, hw, hj⟩, hmin⟩ := least (c m v0) ⟨v0, hv0, rfl⟩
  refine ⟨w, hw, fun k => ⟨?_, fun hk => ⟨w, hw, hk⟩⟩⟩
  rintro ⟨v1, hv1, hk⟩
  exact hj ▸ Nat.le_trans (hmin (c m v1) ⟨v1, hv1, rfl⟩) hk

theorem exhaust (c : Cost W) (m : Nat) (a : D) :
    (∃ k, within W c m k a) ↔ W.HasTrace m a := by
  constructor
  · intro ⟨_, w, hw, _⟩
    exact ⟨w, hw⟩
  · intro ha
    obtain ⟨w, _, budgets⟩ := least_cost W c m ha
    exact ⟨c m w, (budgets _).mpr (Nat.le_refl _)⟩

end TraceSections

variable {D : Type u} (W : Windows.{u,v} D)

abbrev Cost := TraceSections.Cost W

def finiteTraces (c : Cost W) (m k : Nat) : Set D :=
  TraceSections.within W c m k

theorem finiteTraces_mono (c : Cost W) (m : Nat) :
    Monotone (finiteTraces W c m) :=
  fun _ _ hij _ h => TraceSections.mono W c m hij h

theorem finiteTraces_exhaust (c : Cost W) (m : Nat) :
    (⋃ k, finiteTraces W c m k) = W.admitted m := by
  apply Set.ext
  intro a
  rw [Set.mem_iUnion]
  exact TraceSections.exhaust W c m a

/-- Compute all-window mass from measurable increasing finite sections. -/
theorem window_mass [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (c : Cost W) (hS : ∀ m k, MeasurableSet (finiteTraces W c m k)) :
    μ W.allAdmitted = ⨅ m, ⨆ k, μ (finiteTraces W c m k) := by
  have hm (m : Nat) : MeasurableSet (W.admitted m) := by
    rw [← finiteTraces_exhaust W c m]
    exact MeasurableSet.iUnion (hS m)
  have hmass (m : Nat) : μ (W.admitted m) = ⨆ k, μ (finiteTraces W c m k) := by
    rw [← finiteTraces_exhaust W c m]
    apply Monotone.measure_iUnion
    exact finiteTraces_mono W c m
  unfold Windows.allAdmitted
  rw [W.admitted_antitone.measure_iInter
    (fun m => (hm m).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
  simp_rw [hmass]

/-- Minimal conclusion of the finite-window branch. -/
structure WindowRoute [MeasurableSpace D]
    (μ : Measure D) (M : Model D) : Prop where
  support : Set D
  full : μ support = 1
  gap : μ (support \ M.admitted) = 0

/-- Build the route from the finite-section calculation. -/
theorem windowRoute_of_sections [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (c : Cost W)
    (hS : ∀ m k, MeasurableSet (finiteTraces W c m k))
    (hcover : ∀ m, (⨆ k, μ (finiteTraces W c m k)) = 1)
    (hgap : μ (W.allAdmitted \ M.admitted) = 0) :
    WindowRoute μ M := by
  refine ⟨W.allAdmitted, ?_, hgap⟩
  rw [window_mass W μ c hS]
  simp [hcover]

/-- Exact compatible-family realization makes the realization gap empty. -/
theorem null_gap_of_realization [MeasurableSpace D]
    (μ : Measure D) (M : Model.{u,w} D)
    (R : W.Realization M.trace) :
    μ (W.allAdmitted \ M.admitted) = 0 := by
  have hEq : W.allAdmitted = M.admitted := by
    symm
    simpa [Model.admitted] using W.range_global_eq_allAdmitted R
  rw [hEq]
  simp

/-- Close one MMSM cell through finite windows. -/
theorem frontier_of_windows [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (hA : MeasurableSet M.admitted)
    (hs : M.admitted ⊆ M.regular)
    (h : WindowRoute μ M) : FrontierAt μ M :=
  ⟨hA, hs, full_of_null_gap μ h.full h.gap⟩

end BTierLeanTreeMirror.MMSM
