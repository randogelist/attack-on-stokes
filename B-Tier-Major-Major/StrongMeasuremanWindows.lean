import Spine.M07.RegularRepresentation
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Original-trace admission from compatible windows (SM03)

Window index n stands for the positive integer horizon n + 1. Shortening a raw
witness requires only existence of a shorter witness with the same trace. The
equal-trace quotient makes the restriction canonical. To identify the resulting
families with a separately selected global space, its actual realization and
trace-preserving restriction are explicit inputs.
-/

open Set MeasureTheory AttackOnStokes
open scoped ENNReal

namespace StrongMeasureman

universe u v w

structure Windows (D : Type u) where
  Witness : ℕ → Type v
  trace : ∀ n, Witness n → D
  shorten : ∀ {m n}, m ≤ n → range (trace n) ⊆ range (trace m)

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

/-- The admitted event on one window is the actual image of the readout. -/
def admitted (n : ℕ) : Set D := range (W.trace n)

abbrev Class (n : ℕ) := Quotient (GGHReadoutSetoid (W.trace n))

def read (n : ℕ) : W.Class n → D := gghQuotientReadout (W.trace n)

theorem read_injective (n : ℕ) : Function.Injective (W.read n) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  exact Quotient.sound h

theorem read_mem (n : ℕ) (x : W.Class n) : W.read n x ∈ W.admitted n := by
  refine Quotient.inductionOn x ?_
  intro w
  exact ⟨w, rfl⟩

private noncomputable def classAt (n : ℕ) (a : D) (h : a ∈ W.admitted n) : W.Class n :=
  Quotient.mk _ h.choose

private theorem read_classAt (n : ℕ) (a : D) (h : a ∈ W.admitted n) :
    W.read n (W.classAt n a h) = a := h.choose_spec

theorem range_read (n : ℕ) : range (W.read n) = W.admitted n := by
  ext a
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ W.read_mem n x,
    fun h ↦ ⟨W.classAt n a h, W.read_classAt n a h⟩⟩

theorem admitted_antitone : Antitone W.admitted := fun _ _ h ↦ W.shorten h

/-- Equal readouts give the same shorter class, regardless of the shortening witness. -/
noncomputable def restrict {m n : ℕ} (hmn : m ≤ n) (x : W.Class n) : W.Class m :=
  W.classAt m (W.read n x) (W.shorten hmn (W.read_mem n x))

@[simp] theorem read_restrict {m n : ℕ} (hmn : m ≤ n) (x : W.Class n) :
    W.read m (W.restrict hmn x) = W.read n x :=
  W.read_classAt m _ _

@[simp] theorem restrict_self (n : ℕ) (x : W.Class n) : W.restrict (le_refl n) x = x :=
  W.read_injective n (W.read_restrict _ x)

theorem restrict_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (x : W.Class n) :
    W.restrict hlm (W.restrict hmn x) = W.restrict (hlm.trans hmn) x := by
  apply W.read_injective l
  simp

structure Family where
  atWindow : ∀ n, W.Class n
  compatible : ∀ {m n} (hmn : m ≤ n), W.restrict hmn (atWindow n) = atWindow m

/-- The selected witnesses at each horizon have trace a. Injectivity of quotient
readout proves their compatibility without coherence assumptions on raw witnesses. -/
theorem exists_family_of_mem_iInter (a : D) (ha : a ∈ ⋂ n, W.admitted n) :
    ∃ c : W.Family, ∀ n, W.read n (c.atWindow n) = a := by
  have hn := mem_iInter.mp ha
  let c : W.Family := {
    atWindow := fun n ↦ W.classAt n a (hn n)
    compatible := fun {m n} hmn ↦ W.read_injective m (by
      rw [W.read_restrict, W.read_classAt, W.read_classAt]) }
  exact ⟨c, fun n ↦ W.read_classAt n a (hn n)⟩

theorem family_trace_constant (c : W.Family) (n : ℕ) :
    W.read n (c.atWindow n) = W.read 0 (c.atWindow 0) := by
  rw [← c.compatible (Nat.zero_le n), W.read_restrict]

/-- Comparison with the selected global witness space. Realization produces
one global witness whose restrictions agree with every member of the family. -/
structure Realization {G : Type w} (globalTrace : G → D) where
  atWindow : G → ∀ n, W.Class n
  trace_preserved : ∀ g n, W.read n (atWindow g n) = globalTrace g
  realize : ∀ c : W.Family, ∃ g : G, ∀ n, atWindow g n = c.atWindow n

/-- The compatible-family model satisfies realization by construction. -/
def familyRealization : W.Realization (fun c : W.Family ↦ W.read 0 (c.atWindow 0)) where
  atWindow c := c.atWindow
  trace_preserved := W.family_trace_constant
  realize c := ⟨c, fun _ ↦ rfl⟩

variable {G : Type w} {globalTrace : G → D}

/-- The global trace image equals the intersection of the finite trace images. -/
theorem range_global_eq_iInter (R : W.Realization globalTrace) :
    range globalTrace = ⋂ n, W.admitted n := by
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    exact mem_iInter.mpr fun n ↦ R.trace_preserved g n ▸ W.read_mem n (R.atWindow g n)
  · intro ha
    obtain ⟨c, hc⟩ := W.exists_family_of_mem_iInter a ha
    obtain ⟨g, hg⟩ := R.realize c
    exact ⟨g, (R.trace_preserved g 0).symm.trans ((congrArg (W.read 0) (hg 0)).trans (hc 0))⟩

/-- Measurable finite windows also give a measurable selected global trace image. -/
theorem measurableSet_range_global [MeasurableSpace D] (R : W.Realization globalTrace)
    (hm : ∀ n, MeasurableSet (W.admitted n)) : MeasurableSet (range globalTrace) := by
  rw [W.range_global_eq_iInter R]
  exact MeasurableSet.iInter hm

/-- Every regular datum absent from the global image is absent on some window. -/
theorem regular_gap_eq_iUnion (R : W.Realization globalTrace) (regular : Set D) :
    regular \ range globalTrace = ⋃ n, regular \ W.admitted n := by
  rw [W.range_global_eq_iInter R, sdiff_iInter]

/-- Countable continuity from below identifies the global lift gap with the
supremum of the finite-window lift gaps. -/
theorem measure_regular_gap_eq_iSup [MeasurableSpace D] (μ : Measure D)
    (R : W.Realization globalTrace) (regular : Set D) :
    μ (regular \ range globalTrace) = ⨆ n, μ (regular \ W.admitted n) := by
  rw [W.regular_gap_eq_iUnion R regular]
  apply Monotone.measure_iUnion
  exact fun _ _ h _ hx ↦ ⟨hx.1, fun hmem ↦ hx.2 (W.admitted_antitone h hmem)⟩

theorem full_measure_iff_all_windows [MeasurableSpace D] (μ : Measure D)
    [IsProbabilityMeasure μ] (R : W.Realization globalTrace)
    (hm : ∀ n, MeasurableSet (W.admitted n)) :
    μ (range globalTrace) = 1 ↔ ∀ n, μ (W.admitted n) = 1 := by
  rw [W.range_global_eq_iInter R]
  constructor
  · intro h n
    exact le_antisymm prob_le_one (h ▸ measure_mono (iInter_subset W.admitted n))
  · intro h
    rw [W.admitted_antitone.measure_iInter (fun n ↦ (hm n).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩]
    simp [h]

end Windows
end StrongMeasureman
