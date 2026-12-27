import MMSMPhysical.Spine.Frontier

/-!
P02. Assemble native maximal fronts from compatible finite classical windows.
The supremum and Euclidean locality arguments adapt
PriorityBase/H0108/PriorityBase/DimensionalClassicalFront.lean in attack-on-stokes.
Both index sets here use only finite real horizons. A competing Euclidean
evolution of arbitrary lifetime is first restricted to such horizons.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

namespace MMSMPhysical.CXCore

/-- Every attainable positive finite time, without a pressure restriction on
the competing Euclidean solution. -/
abbrev Window (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) :=
  {H : ℝ // 0 < H ∧ ∃ v p, Solves i ν a v p H}

/-- The periodic charge is bounded on compact subintervals of each window.
The chosen Euclidean pressure is in L² and the kinetic bound is independent
of the window. It can depend on the initial datum and viscosity. -/
def WindowBounds : ∀ (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i),
    (ℝ → SpaceField i) → (ℝ → ScalarField i) → Prop
  | (d, .torus), ν, a, u, _ =>
      ∀ I : Window (d, .torus) ν a,
        Physical.CompactWindowBounds (fun t => Physical.charge (d := d.val) (u t))
          (ENNReal.ofReal I.val)
  | (d, .wholeSpace), ν, a, u, p =>
      (∀ I : Window (d, .wholeSpace) ν a, ∀ t, Euclidean.Active (ENNReal.ofReal I.val) t →
        MemLp (show Euclidean.Space d.val → ℝ from p t) 2 volume) ∧
      (∃ B : ℝ≥0, ∀ I : Window (d, .wholeSpace) ν a, ∀ t,
        Euclidean.Active (ENNReal.ofReal I.val) t →
          (∫⁻ x : Euclidean.Space d.val, ENNReal.ofReal (‖u t x‖ ^ 2)) ≤ (B : ℝ≥0∞))

/-- One common velocity and pressure on overlapping classical intervals.
Only the values on the attainable intervals enter the hypotheses. -/
structure Windows where
  velocity : ∀ i : MMSM.Case, MMSM.RealViscosity → Data i → ℝ → SpaceField i
  pressure : ∀ i : MMSM.Case, MMSM.RealViscosity → Data i → ℝ → ScalarField i
  initial : ∀ i ν a, Nonempty (Window i ν a)
  compatible : ∀ i ν a (I : Window i ν a) (H : ℝ), 0 < H → H ≤ I.val →
    Solves i ν a (velocity i ν a) (pressure i ν a) H
  bounds : ∀ i ν a, WindowBounds i ν a (velocity i ν a) (pressure i ν a)

def duration (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) : ℝ≥0∞ :=
  ⨆ I : Window i ν a, ENNReal.ofReal I.val

private theorem window_le {i : MMSM.Case} {ν : MMSM.RealViscosity} {a : Data i}
    (I : Window i ν a) : ENNReal.ofReal I.val ≤ duration i ν a :=
  le_iSup (fun J : Window i ν a => ENNReal.ofReal J.val) I

private theorem covered {i : MMSM.Case} {ν : MMSM.RealViscosity} {a : Data i}
    {s : ℝ≥0∞} (h : s < duration i ν a) :
    ∃ I : Window i ν a, s < ENNReal.ofReal I.val :=
  lt_iSup_iff.mp h

private theorem restrict_whole {d : ℕ} {ν : ℝ} {a : Euclidean.Datum d}
    {v : Euclidean.Velocity d} {p : Euclidean.Pressure d} {σ τ : ℝ≥0∞}
    (h : Euclidean.Evolution ν a v p τ) (hs : 0 < σ) (hle : σ ≤ τ) :
    Euclidean.Evolution ν a v p σ := by
  have inc (t : ℝ) (ht : Euclidean.Active σ t) : Euclidean.Active τ t :=
    ⟨ht.1, ht.2.trans_le hle⟩
  obtain ⟨B, bound⟩ := h.energy_bound
  exact {
    positive := hs
    velocity_smooth := h.velocity_smooth.mono (fun z hz => inc z.1 hz)
    pressure_smooth := h.pressure_smooth.mono (fun z hz => inc z.1 hz)
    initial := h.initial
    solenoidal := fun t ht => h.solenoidal t (inc t ht)
    equation := fun t ht => h.equation t (inc t ht)
    finite_slices := fun t ht => h.finite_slices t (inc t ht)
    sobolev_windows := fun m H hH hl => h.sobolev_windows m H hH (hl.trans_le hle)
    energy_bound := ⟨B, fun t ht => bound t (inc t ht)⟩ }

/-- Only locality and the common kinetic bound are needed to pass the
Euclidean evolution to the supremum. -/
private theorem whole_union {d : ℕ} {ν : ℝ} {a : Euclidean.Datum d}
    {v : Euclidean.Velocity d} {p : Euclidean.Pressure d}
    {A : Type} (σ : A → ℝ≥0∞) (initial : Nonempty A)
    (compatible : ∀ I, Euclidean.Evolution ν a v p (σ I))
    (kinetic : ∃ B : ℝ≥0, ∀ I, ∀ t, Euclidean.Active (σ I) t →
      (∫⁻ x : Euclidean.Space d, ENNReal.ofReal (‖v t x‖ ^ 2)) ≤ (B : ℝ≥0∞)) :
    Euclidean.Evolution ν a v p (⨆ I, σ I) := by
  let τ := ⨆ I, σ I
  have covers (t : ℝ) (ht : ENNReal.ofReal t < τ) :
      ∃ I, ENNReal.ofReal t < σ I := lt_iSup_iff.mp ht
  have localSet (I : A) (z : ℝ × Euclidean.Space d) (hz : ENNReal.ofReal z.1 < σ I) :
      {y : ℝ × Euclidean.Space d | Euclidean.Active (σ I) y.1} ∈
        𝓝[{y : ℝ × Euclidean.Space d | Euclidean.Active τ y.1}] z := by
    have nh : {y : ℝ × Euclidean.Space d | ENNReal.ofReal y.1 < σ I} ∈ 𝓝 z :=
      (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_fst) continuous_const).mem_nhds hz
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds nh] with y hy hlt
    exact ⟨hy.1, hlt⟩
  obtain ⟨I⟩ := initial
  refine ⟨(compatible I).positive.trans_le (le_iSup σ I), ?_, ?_,
    (compatible I).initial, ?_, ?_, ?_, ?_, ?_⟩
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

theorem Windows.front (w : Windows) (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) :
    Maximal i ν a (w.velocity i ν a) (w.pressure i ν a) (duration i ν a) := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus =>
    obtain ⟨I⟩ := w.initial (d, .torus) ν a
    refine ⟨⟨(ENNReal.ofReal_pos.mpr I.property.1).trans_le (window_le I), ?_, ?_⟩, ?_⟩
    · intro H hH hl
      obtain ⟨J, hJ⟩ := covered hl
      exact w.compatible (d, .torus) ν a J H hH
        ((ENNReal.ofReal_lt_ofReal_iff J.property.1).mp hJ).le
    · intro H v p hH hv
      exact window_le (i := (d, .torus)) (ν := ν) (a := a) ⟨H, hH, v, p, hv⟩
    · intro H hH hl
      obtain ⟨J, hJ⟩ := covered hl
      exact w.bounds (d, .torus) ν a J H hH hJ
  | wholeSpace =>
    obtain ⟨gauge, kinetic⟩ := w.bounds (d, .wholeSpace) ν a
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact whole_union (fun I : Window (d, .wholeSpace) ν a => ENNReal.ofReal I.val)
        (w.initial (d, .wholeSpace) ν a)
        (fun I => w.compatible (d, .wholeSpace) ν a I I.val I.property.1 le_rfl) kinetic
    · intro σ v p hv
      by_contra h
      obtain ⟨H, _, hH, hσ⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge h)
      have hp : 0 < ENNReal.ofReal H := lt_of_le_of_lt bot_le hH
      have hwin := restrict_whole hv hp hσ.le
      exact (not_lt_of_ge (window_le (i := (d, .wholeSpace)) (ν := ν) (a := a)
        ⟨H, ENNReal.ofReal_pos.mp hp, v, p, hwin⟩)) hH
    · intro t ht
      obtain ⟨J, hJ⟩ := covered ht.2
      exact gauge J t ⟨ht.1, hJ⟩

def flows (w : Windows) : Flows := fun i ν =>
  { lifetime := duration i ν
    velocity := w.velocity i ν
    pressure := w.pressure i ν
    front := w.front i ν }

/-- A strict survival inequality always supplies a finite witnessing interval,
including when the lifetime is infinite. -/
theorem extends_of_survival {i : MMSM.Case} {ν : MMSM.RealViscosity}
    (F : Flow i ν) {a : Data i} {n : ℕ} (h : a ∈ F.evolution.survives n) :
    ExtendsPast i ν n a := by
  change ((n + 1 : ℕ) : ℝ≥0∞) < F.lifetime a at h
  obtain ⟨H, _, hH, hl⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hp : 0 < ENNReal.ofReal H := lt_of_le_of_lt bot_le hH
  refine ⟨H, ENNReal.ofReal_pos.mp hp, hH, F.velocity a, F.pressure a, ?_⟩
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact (F.front a).1.classical H (ENNReal.ofReal_pos.mp hp) hl
  | wholeSpace => exact restrict_whole (F.front a).1.toEvolution hp hl.le

end MMSMPhysical.CXCore
end
