import Ramanujanse.T3SparseGeneratorDefect.Spine.Dichotomy
import MethbokeAddon.EhrenfestObstruction.Root

/-!
Native periodic Navier–Stokes receiver. All PDE realizations are explicit
arguments. The dynamical obstruction is imported from the project.
-/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace T3SparseGeneratorDefect

open SingularClosure MethbokeAddon.EhrenfestObstruction

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ν : ℝ}

/-- Read out actual smooth velocity and pressure from regular smooth data. -/
structure NativeReadout (D : Model H X ν) where
  initial : SmoothDatum → H
  solve : ∀ a : SmoothDatum, initial a ∈ D.regular →
    ∃ (U : Velocity) (p : Pressure), GlobalSmoothNSE ν a.val U p

/-- A regular prefix of the same generator, with a continuous initial trace.
Regularity can be propagated backwards from its positive-time endpoint. -/
def GeneratorPrefix (D : Model H X ν) (a b : H) : Prop :=
  ∃ (T : ℝ) (u : ℝ → H), 0 < T ∧ u 0 = a ∧ u T = b ∧
    ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Ioo (0 : ℝ) T,
      ∃ x : X, D.embed x = u t ∧ HasDerivAt u (D.F x) t

/-- Smoothing and gluing are used solely for the reverse implication. -/
structure SmoothRestart (D : Model H X ν) (N : NativeReadout D) : Prop where
  smooth : ∀ a : H, ∃ b : SmoothDatum, GeneratorPrefix D a (N.initial b)
  glue : ∀ a b : H, GeneratorPrefix D a b → b ∈ D.regular → a ∈ D.regular
  lift : ∀ (b : SmoothDatum) (U : Velocity) (p : Pressure),
    GlobalSmoothNSE ν b.val U p → N.initial b ∈ D.regular

theorem NSE_B_OF_GLOBAL (D : Model H X ν) (N : NativeReadout D)
    (h : D.Global) : NSE_B ν := by
  intro a ha
  apply N.solve ⟨a, ha⟩
  unfold Model.Global at h
  rw [h]
  exact mem_univ _

theorem GLOBAL_OF_NSE_B (D : Model H X ν) (N : NativeReadout D) (R : SmoothRestart D N)
    (h : NSE_B ν) : D.Global := by
  change D.regular = univ
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨b, hb⟩ := R.smooth a
  obtain ⟨U, p, hg⟩ := h b.val b.property
  exact R.glue a (N.initial b) hb (R.lift b U p hg)

variable [TopologicalSpace X]

theorem SCB_SPARSE_OBSTRUCTION (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (N : NativeReadout D) (hs : StoppedCommutatorBound ν) :
    Obstruction D :=
  T3_OBSTRUCTION_TRANSFER D G P (NSE_B_OF_GLOBAL D N)
    (EHRENFEST_OBSTRUCTION ν D.nu_pos) hs

theorem SCB_SPARSE_DEFECT_ONE (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (N : NativeReadout D) (hs : StoppedCommutatorBound ν) :
    D.defect = 1 ∧ ¬ CX_T3_SPARSE_GENERATOR D := by
  have h := SCB_SPARSE_OBSTRUCTION D G P N hs
  exact ⟨h.value, h.no_generator⟩

theorem SCB_BAD_REGULAR_PROBE (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (N : NativeReadout D) (hs : StoppedCommutatorBound ν)
    (V : Potential H) (c : ℝ) (hc : 0 < c) :
    ∃ x : X, D.embed x ∈ D.probes ∧ D.embed x ∈ D.regular ∧
      0 < D.q x ∧ -c * D.q x < D.slope V x := by
  obtain ⟨b, hb⟩ := (SCB_SPARSE_OBSTRUCTION D G P N hs).bad_probe V c hc
  exact ⟨D.dilate b.val, ⟨b.val, b.property, rfl⟩,
    G.probe_regular b.val b.property, D.q_probe_pos b, hb⟩

/-- A single continuous Fourier coordinate witnesses thinness. The measure
hypothesis concerns that coordinate alone and does not enter the gap proof. -/
theorem SCB_NULL_PROBE_OBSTRUCTION [MeasurableSpace H] (D : Model H X ν)
    (G : Geometry D) (P : Forward D) (N : NativeReadout D)
    (μ : MeasureTheory.Measure H) (L : H →L[ℝ] ℝ)
    (hL : ∀ a, L (D.J a) = 0) (hμ : μ {a : H | L a = 0} = 0)
    (hs : StoppedCommutatorBound ν) :
    D.probes.Countable ∧ D.probes ⊆ D.regular ∧ μ (closure D.probes) = 0 ∧
      Obstruction D :=
  ⟨D.probes_countable G, D.probes_regular G, D.probes_closure_null μ L hL hμ,
    SCB_SPARSE_OBSTRUCTION D G P N hs⟩

theorem T3_SPARSE_GENERATOR_IFF_NSE_B (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (B : Recovery D) (N : NativeReadout D) (R : SmoothRestart D N) :
    CX_T3_SPARSE_GENERATOR D ↔ NSE_B ν :=
  (T3_SPARSE_GENERATOR_IFF D G P B).trans ⟨NSE_B_OF_GLOBAL D N, GLOBAL_OF_NSE_B D N R⟩

theorem T3_SPARSE_DEFECT_NSE_B (D : Model H X ν) (G : Geometry D)
    (P : Forward D) (B : Recovery D) (N : NativeReadout D) (R : SmoothRestart D N) :
    (D.defect = 0 ↔ NSE_B ν) ∧ (D.defect = 1 ↔ ¬ NSE_B ν) ∧
      (D.defect = 0 ∨ D.defect = 1) := by
  have he : D.Global ↔ NSE_B ν := ⟨NSE_B_OF_GLOBAL D N, GLOBAL_OF_NSE_B D N R⟩
  obtain ⟨hz, ho, hd⟩ := T3_SPARSE_DEFECT_DICHOTOMY D G P B
  exact ⟨hz.trans he, ho.trans (not_congr he), hd⟩

end T3SparseGeneratorDefect

end
