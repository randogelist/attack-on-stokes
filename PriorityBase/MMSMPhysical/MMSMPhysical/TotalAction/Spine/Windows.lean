import MMSMPhysical.TotalAction.Spine.Prelude

/-!
MMSM total action r5. The first window has horizon one.
Calibration distinguishes global existence from finite total cost.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.TotalAction

/-- Equation (25), for one path. -/
def total (J : ℕ → ℝ≥0∞) : ℝ≥0∞ := ⨆ n, J n

def Cal (τ : ℝ≥0∞) (J : ℕ → ℝ≥0∞) : Prop :=
  ∀ n : ℕ, J n ≠ ⊤ ↔ ((n + 1 : ℕ) : ℝ≥0∞) < τ

variable {τ : ℝ≥0∞} {J : ℕ → ℝ≥0∞}

theorem window_le (J : ℕ → ℝ≥0∞) (n : ℕ) : J n ≤ total J :=
  le_iSup J n

theorem finite_total_of_bound {B : ℝ≥0∞} (hB : B < ⊤)
    (h : ∀ n, J n ≤ B) : total J < ⊤ :=
  lt_of_le_of_lt (iSup_le h) hB

theorem global_iff_all (h : Cal τ J) :
    τ = ⊤ ↔ ∀ n, J n ≠ ⊤ := by
  constructor
  · intro ht n
    apply (h n).mpr
    rw [ht]
    exact ENNReal.natCast_lt_top _
  · intro hf
    by_contra ht
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ht
    have le : (n : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr (Nat.le_succ n)
    exact hn.not_ge (le.trans ((h n).mp (hf n)).le)

theorem global_of_finite (h : Cal τ J) (hf : total J < ⊤) : τ = ⊤ :=
  (global_iff_all h).mpr fun n => (lt_of_le_of_lt (window_le J n) hf).ne

theorem total_top_of_failure (h : Cal τ J) (ht : τ ≠ ⊤) :
    total J = ⊤ := by
  by_contra hn
  exact ht (global_of_finite h (lt_top_iff_ne_top.mpr hn))

def escape (τ : ℝ≥0∞) (J : ℕ → ℝ≥0∞) : Prop :=
  τ = ⊤ ∧ total J = ⊤

theorem total_top_iff (h : Cal τ J) :
    total J = ⊤ ↔ τ ≠ ⊤ ∨ escape τ J := by
  constructor
  · intro ht
    by_cases hτ : τ = ⊤
    · exact .inr ⟨hτ, ht⟩
    · exact .inl hτ
  · rintro (hf | ⟨_, hj⟩)
    · exact total_top_of_failure h hf
    · exact hj

theorem total_iff (h : Cal τ J) (hGlobal : τ = ⊤ → total J < ⊤) :
    total J < ⊤ ↔ τ = ⊤ :=
  ⟨global_of_finite h, hGlobal⟩

/-- Test case preventing an invalid inference from countably many windows. -/
theorem finite_every_unbounded :
    ∃ j : ℕ → ℝ≥0∞, Cal ⊤ j ∧ escape ⊤ j := by
  refine ⟨fun n => (n : ℝ≥0∞), ?_, rfl, ?_⟩
  · exact fun n => ⟨fun _ => ENNReal.natCast_lt_top _,
      fun _ => (ENNReal.natCast_lt_top n).ne⟩
  · by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
    exact hn.not_ge (window_le (fun m => (m : ℝ≥0∞)) n)

theorem floor_window {H : ℝ} (h : Cal τ J)
    (hstep : ENNReal.ofReal H < τ → total J < ⊤) :
    (J ⌊H⌋₊ ≠ ⊤ ↔ total J < ⊤) ∧
    (total J = ⊤ ↔ τ ≤ ENNReal.ofReal H) := by
  have hb : ENNReal.ofReal H ≤ ((⌊H⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one H).le
  constructor
  · exact ⟨fun hj => hstep (hb.trans_lt ((h _).mp hj)),
      fun hf => (lt_of_le_of_lt (window_le J _) hf).ne⟩
  · constructor
    · intro hj
      exact le_of_not_gt fun hh => (hstep hh).ne hj
    · intro hτ
      apply total_top_of_failure h
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hτ

section Measure
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (life : X → ℝ≥0∞) (A : ℕ → X → ℝ≥0∞)

theorem failure_union (hc : ∀ a, Cal (life a) (fun n => A n a)) :
    {a | total (fun n => A n a) = ⊤} =
      {a | life a ≠ ⊤} ∪ {a | escape (life a) (fun n => A n a)} := by
  ext a
  exact total_top_iff (hc a)

/-- Exact residual mass under finite-horizon nullity, with no PDE inputs. -/
theorem residual_mass (hc : ∀ a, Cal (life a) (fun n => A n a))
    (hw : ∀ n, μ {a | A n a = ⊤} = 0) :
    μ {a | total (fun n => A n a) = ⊤} =
      μ {a | escape (life a) (fun n => A n a)} := by
  have hi : {a | life a ≠ ⊤} ⊆ ⋃ n, {a | A n a = ⊤} := by
    intro a ha
    by_contra he
    change life a ≠ ⊤ at ha
    exact ha ((global_iff_all (hc a)).mpr fun n h =>
      he (Set.mem_iUnion.mpr ⟨n, h⟩))
  have hn := measure_mono_null hi (measure_iUnion_null hw)
  rw [failure_union life A hc]
  apply le_antisymm
  · exact (measure_union_le _ _).trans (by rw [hn, zero_add])
  · exact measure_mono Set.subset_union_right

theorem null_iff_windows (hc : ∀ a, Cal (life a) (fun n => A n a))
    (hGlobal : ∀ a, life a = ⊤ → total (fun n => A n a) < ⊤) :
    μ {a | total (fun n => A n a) = ⊤} = 0 ↔
      ∀ n, μ {a | A n a = ⊤} = 0 := by
  constructor
  · intro h n
    refine measure_mono_null ?_ h
    intro a ha
    change A n a = ⊤ at ha
    exact top_unique (ha.ge.trans (window_le (fun m => A m a) n))
  · intro h
    rw [residual_mass μ life A hc h]
    have he : {a | escape (life a) (fun n => A n a)} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun a ha => (hGlobal a ha.1).ne ha.2
    rw [he, measure_empty]

end Measure
end MMSMPhysical.TotalAction
end
