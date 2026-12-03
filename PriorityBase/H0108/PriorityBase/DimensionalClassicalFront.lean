import MeasuremanPeriodicRegularity
import MeasuremanEuclideanEvolution

/-! Maximal classical fronts on the unit torus and on Euclidean space.
The viscosity is fixed throughout. The front has infinite lifetime for the
inverse-Fourier-mass classes in which a global native solution is available.
-/

namespace PriorityBase.ClassicalFront
open ModifiedNSE Measureman Filter FourierTransform MeasureTheory
open scoped ENNReal NNReal Topology

/-- Each domain's full existence claim allows finite and infinite maximal lifetimes. -/
def ExistsOnBothDomains (d : ℕ) (ν : ℝ) : Prop :=
  (∀ a : Physical.Field d, Periodic.Admissible a →
    ∃ τ u p, Periodic.MaximalFront ν a u p τ) ∧
  (∀ a : Euclidean.Datum d, ∃ τ u p, Euclidean.MaximalFront ν a u p τ)

abbrev PeriodicWindow {d : ℕ} (ν : ℝ) (a : Physical.Field d) :=
  {T : ℝ // 0 < T ∧ ∃ u p, Periodic.ClassicalOn ν a u p T}

abbrev EuclideanWindow {d : ℕ} (ν : ℝ) (a : Euclidean.Datum d) :=
  {σ : ℝ≥0∞ // ∃ u p, Euclidean.Evolution ν a u p σ}

/-- A common physical representative on shorter local windows has a maximal
front. Its lifetime is the supremum of all attainable horizons. -/
theorem periodic_of_compatible_windows {d : ℕ} {ν : ℝ} {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Periodic.Pressure d}
    (initial : Nonempty (PeriodicWindow ν a))
    (compatible : ∀ I : PeriodicWindow ν a, ∀ T : ℝ, 0 < T → T < I.val →
      Periodic.ClassicalOn ν a u p T) :
    Periodic.MaximalFront ν a u p (⨆ I : PeriodicWindow ν a, ENNReal.ofReal I.val) := by
  obtain ⟨I⟩ := initial
  refine ⟨(ENNReal.ofReal_pos.mpr I.property.1).trans_le (le_iSup (fun J : PeriodicWindow ν a => ENNReal.ofReal J.val) I), ?_, ?_⟩
  · intro T hT hl
    obtain ⟨J, hJ⟩ := lt_iSup_iff.mp hl
    exact compatible J T hT ((ENNReal.ofReal_lt_ofReal_iff J.property.1).mp hJ)
  · intro T v r hT hv
    exact le_iSup (fun I : PeriodicWindow ν a => ENNReal.ofReal I.val) ⟨T, hT, v, r, hv⟩

/-- On Euclidean space, local smoothness and compact-window moment bounds
pass to the union of compatible windows. The native evolution also
requires one kinetic-energy bound uniform over that union. -/
theorem euclidean_of_compatible_windows {d : ℕ} {ν : ℝ} {a : Euclidean.Datum d}
    {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}
    (initial : Nonempty (EuclideanWindow ν a))
    (compatible : ∀ I : EuclideanWindow ν a, Euclidean.Evolution ν a u p I.val)
    (kinetic : ∃ B : ℝ≥0, ∀ I : EuclideanWindow ν a, ∀ t, Euclidean.Active I.val t →
      (∫⁻ x : Euclidean.Space d, ENNReal.ofReal (‖u t x‖ ^ 2)) ≤ (B : ℝ≥0∞)) :
    Euclidean.MaximalFront ν a u p (⨆ I : EuclideanWindow ν a, I.val) := by
  let τ := ⨆ I : EuclideanWindow ν a, I.val
  have covers (t : ℝ) (ht : ENNReal.ofReal t < τ) :
      ∃ I : EuclideanWindow ν a, ENNReal.ofReal t < I.val := lt_iSup_iff.mp ht
  have localSet (I : EuclideanWindow ν a) (z : ℝ × Euclidean.Space d)
      (hz : ENNReal.ofReal z.1 < I.val) :
      {y : ℝ × Euclidean.Space d | Euclidean.Active I.val y.1} ∈
        𝓝[{y : ℝ × Euclidean.Space d | Euclidean.Active τ y.1}] z := by
    have nh : {y : ℝ × Euclidean.Space d | ENNReal.ofReal y.1 < I.val} ∈ 𝓝 z :=
      (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_fst) continuous_const).mem_nhds hz
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds nh] with y hy hlt
    exact ⟨hy.1, hlt⟩
  obtain ⟨I⟩ := initial
  refine ⟨⟨(compatible I).positive.trans_le (le_iSup _ I), ?_, ?_,
    (compatible I).initial, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨J, hJ⟩ := covers _ hz.2
    exact ((compatible J).velocity_smooth z ⟨hz.1, hJ⟩).mono_of_mem_nhdsWithin (localSet J z hJ)
  · intro z hz
    obtain ⟨J, hJ⟩ := covers _ hz.2
    exact ((compatible J).pressure_smooth z ⟨hz.1, hJ⟩).mono_of_mem_nhdsWithin (localSet J z hJ)
  · intro t ht
    obtain ⟨J, hJ⟩ := covers t ht.2
    exact (compatible J).solenoidal t ⟨ht.1, hJ⟩
  · intro t ht
    obtain ⟨J, hJ⟩ := covers t ht.2
    exact (compatible J).equation t ⟨ht.1, hJ⟩
  · intro t ht
    obtain ⟨J, hJ⟩ := covers t ht.2
    exact (compatible J).finite_slices t ⟨ht.1, hJ⟩
  · intro m H hH hl
    obtain ⟨J, hJ⟩ := covers H hl
    exact (compatible J).sobolev_windows m H hH hJ
  · obtain ⟨B, bound⟩ := kinetic
    refine ⟨B, fun t ht => ?_⟩
    obtain ⟨J, hJ⟩ := covers t ht.2
    exact bound J t ⟨ht.1, hJ⟩
  · intro σ v r hσ
    exact le_iSup (fun I : EuclideanWindow ν a => I.val) ⟨σ, v, r, hσ⟩

#print axioms periodic_of_compatible_windows
#print axioms euclidean_of_compatible_windows

theorem periodic_of_regular {d : ℕ} {ν : ℝ} {a : Physical.Field d}
    (h : Periodic.Regular ν a) :
    ∃ u p, Periodic.MaximalFront ν a u p ⊤ := by
  obtain ⟨u, p, h⟩ := h
  exact ⟨u, p, ENNReal.zero_lt_top, fun T hT _ => h T hT, fun _ _ _ _ _ => le_top⟩

theorem euclidean_of_regular {d : ℕ} {ν : ℝ} {a : Euclidean.Datum d}
    (h : Euclidean.Regular ν a) :
    ∃ u p, Euclidean.MaximalFront ν a u p ⊤ := by
  obtain ⟨u, p, h⟩ := h
  exact ⟨u, p, h, fun _ _ _ _ => le_top⟩

/-- All smooth, solenoidal, mean-zero periodic data satisfying the native
inverse-mass bound admit a maximal classical front, in every dimension. -/
theorem periodic_of_small_inverse_mass {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (a : Physical.Field d) (ha : Periodic.Admissible a)
    (hs : Wiener.C d * periodicDatumInverseMass a < ν) :
    ∃ u p, Periodic.MaximalFront ν a u p ⊤ :=
  periodic_of_regular (periodic_regular_of_small_inverse_mass ha hν hs)

/-- On ℝᵈ the datum is solenoidal Schwartz and the inverse mass is a
Lebesgue Fourier integral. The native small-data theorem requires d > 1. -/
theorem euclidean_of_small_inverse_mass {d : ℕ} (hd : 1 < d) {ν : ℝ}
    (hν : 0 < ν) (a : Euclidean.Datum d)
    (hs : ‖2 * (Real.pi : ℂ) * Complex.I‖ *
      (∫⁻ x, ‖(𝓕 (SchwartzMap.postcompCLM (complexifyVelocity d) a.value)) x‖ₑ / ‖x‖ₑ).toReal
        < ν * (2 * Real.pi)^2) :
    ∃ u p, Euclidean.MaximalFront ν a u p ⊤ :=
  euclidean_of_regular (native_regular_of_small_inverse_mass hd hν a hs)

#print axioms periodic_of_small_inverse_mass
#print axioms euclidean_of_small_inverse_mass

end PriorityBase.ClassicalFront
