import PriorityBase.PeriodicClassicalUniqueness

/-! Classical witnesses on arbitrarily long windows determine a single global
velocity and normalized pressure on the periodic domain. -/

namespace PriorityBase.PeriodicWindowGluing
open ModifiedNSE ModifiedNSE.Periodic Set Filter
open scoped Topology ContDiff

/-- A classical solution from the original datum exists past the requested time. -/
def Beyond {d : ℕ} (ν : ℝ) (a : Physical.Field d) (H : ℝ) : Prop :=
  ∃ T > H, ∃ u p, ClassicalOn ν a u p T

private theorem restrictWindow {d : ℕ} {ν S T : ℝ} {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Pressure d} (h : ClassicalOn ν a u p T)
    (hST : S ≤ T) : ClassicalOn ν a u p S := by
  have sub : Ico (0 : ℝ) S ⊆ Ico 0 T := Ico_subset_Ico_right hST
  have sub' : Ico (0 : ℝ) S ×ˢ (univ : Set (Space d)) ⊆ Ico 0 T ×ˢ univ :=
    fun z hz => ⟨sub hz.1, hz.2⟩
  exact ⟨h.initial, h.smooth_velocity.mono sub', h.smooth_pressure.mono sub',
    fun t ht => h.equation t (sub ht), fun t ht => h.solenoidal t (sub ht),
    fun t ht => h.mean_zero t (sub ht), fun t ht => h.pressure_mean_zero t (sub ht)⟩

private theorem congrWindow {d : ℕ} {ν H : ℝ} {a : Physical.Field d}
    {u v : Physical.Velocity d} {p q : Pressure d} (h : ClassicalOn ν a u p H)
    (hH : 0 < H) (hv : EqOn v u (Ico 0 H)) (hq : EqOn q p (Ico 0 H)) :
    ClassicalOn ν a v q H := by
  refine ⟨(hv ⟨le_rfl, hH⟩).trans h.initial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.smooth_velocity.congr fun z hz => congrFun (hv hz.1) _
  · exact h.smooth_pressure.congr fun z hz => congrFun (hq hz.1) _
  · intro t ht x i
    have e : (fun r => v r x i) =ᶠ[𝓝[Ici 0] t] (fun r => u r x i) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with r hr hR
      exact congrArg (fun w : Physical.Field d => w x i) (hv ⟨hr, hR⟩)
    rw [e.derivWithin_eq_of_mem ht.1, hv ht, hq ht]
    exact h.equation t ht x i
  · intro t ht
    rw [hv ht]
    exact h.solenoidal t ht
  · intro t ht
    rw [hv ht]
    exact h.mean_zero t ht
  · intro t ht
    rw [hq ht]
    exact h.pressure_mean_zero t ht

/-- Cofinal independent witnesses glue by smooth uniqueness. Positive dimension
and nonnegative viscosity are exactly the hypotheses used for overlap uniqueness. -/
theorem regular_iff_windows {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {a : Physical.Field (d+1)} :
    Regular ν a ↔ ∀ H : ℝ, 0 < H → Beyond ν a H := by
  constructor
  · rintro ⟨u, p, h⟩ H hH
    exact ⟨H + 1, by linarith, u, p, h _ (by linarith)⟩
  · intro windows
    have beyond (t : ℝ) : Beyond ν a (|t| + 1) := windows _ (by positivity)
    choose T hT u p classical using beyond
    have covers (t : ℝ) : t < T t := lt_trans (by linarith [le_abs_self t]) (hT t)
    let v : Physical.Velocity (d+1) := fun t => u t t
    let q : Pressure (d+1) := fun t => p t t
    refine ⟨v, q, ?_⟩
    intro H hH
    have agree (t : ℝ) (ht : t ∈ Ico 0 H) : v t = u H t ∧ q t = p H t := by
      have inside : t ∈ Ico 0 (min (T t) (T H)) :=
        ⟨ht.1, lt_min (covers t) (ht.2.trans (covers H))⟩
      have first := restrictWindow (classical t) (min_le_left (T t) (T H))
      have second := restrictWindow (classical H) (min_le_right (T t) (T H))
      exact ⟨PeriodicUniqueness.velocity_eq hν first second inside,
        PeriodicUniqueness.pressure_eq hν first second inside⟩
    exact congrWindow (restrictWindow (classical H) (covers H).le) hH
      (fun t ht => (agree t ht).1) (fun t ht => (agree t ht).2)

open MeasureTheory
open scoped ENNReal

/-- The native mixed-norm action on a closed time window. -/
noncomputable def serrinAction {d : ℕ} (H : ℝ) (u : Physical.Velocity d) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) H, Physical.serrinDensity (u t)

/-- The probability normalization of the unit torus makes a velocity
supremum bound a pointwise upper bound on the native Serrin density. -/
theorem serrinDensity_le_of_bound {d : ℕ} {u : Physical.Field d} {C : ℝ}
    (h : ∀ x, ‖u x‖ ≤ C) : Physical.serrinDensity u ≤ ENNReal.ofReal C ^ 4 := by
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa only [ENNReal.ofReal_one, one_smul] using
        (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    rw [hc]
    infer_instance
  apply pow_le_pow_left' _ 4
  simpa using eLpNorm_le_of_ae_bound (p := ((2 * d : ℕ) : ℝ≥0∞)) (ae_of_all volume h)

/-- On every strictly preterminal compact window, a classical solution has
finite Serrin action by a uniform bound on the physical velocity. -/
theorem serrinAction_lt_top {d : ℕ} {ν H T : ℝ} {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Pressure d} (h : ClassicalOn ν a u p T)
    (hHT : H < T) : serrinAction H u < ⊤ := by
  let F : Icc (0 : ℝ) H × Torus d → Space d := fun z => u z.1.val z.2
  have circ : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have cont : Continuous F := by
    apply (IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.piMap
      (fun _ : Fin d => circ))).continuous_comp_iff.mp
    let lift : Icc (0 : ℝ) H × (Fin d → ℝ) → ℝ × Space d :=
      fun z => (z.1.val, WithLp.toLp 2 z.2)
    have hc : Continuous lift := (continuous_subtype_val.comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp continuous_snd)
    exact h.smooth_velocity.continuousOn.comp_continuous hc
      (fun z => ⟨⟨z.1.property.1, z.1.property.2.trans_lt hHT⟩, mem_univ _⟩)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  have point (t : ℝ) (ht : t ∈ Icc 0 H) : Physical.serrinDensity (u t) ≤ ENNReal.ofReal C ^ 4 :=
    serrinDensity_le_of_bound (fun x => hC (⟨t, ht⟩, x) (mem_univ _))
  have bound : serrinAction H u ≤ (∫⁻ _ : ℝ in Icc 0 H, ENNReal.ofReal C ^ 4) :=
    setLIntegral_mono measurable_const point
  rw [setLIntegral_const] at bound
  exact bound.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    measure_Icc_lt_top)

/-- The window action depends only on the datum and viscosity, regardless
of which longer classical witness is used to evaluate it. -/
theorem serrinAction_eq {d : ℕ} {ν H S T : ℝ} {a : Physical.Field (d+1)}
    {u v : Physical.Velocity (d+1)} {p q : Pressure (d+1)} (hν : 0 ≤ ν)
    (hu : ClassicalOn ν a u p S) (hv : ClassicalOn ν a v q T)
    (hS : H < S) (hT : H < T) : serrinAction H u = serrinAction H v := by
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have inside : t ∈ Ico 0 (min S T) := ⟨ht.1, ht.2.trans_lt (lt_min hS hT)⟩
  exact congrArg Physical.serrinDensity (PeriodicUniqueness.velocity_eq hν
    (restrictWindow hu (min_le_left S T)) (restrictWindow hv (min_le_right S T)) inside)

/-- The full affine line through two admissible periodic data is admissible. -/
theorem admissible_affine {d : ℕ} {c a : Physical.Field (d+1)}
    (hc : Admissible c) (ha : Admissible a) (s : ℝ) :
    Admissible ((1 - s) • c + s • a) :=
  PeriodicUniqueness.admissible_linearCombination hc ha (1 - s) s

end PriorityBase.PeriodicWindowGluing
