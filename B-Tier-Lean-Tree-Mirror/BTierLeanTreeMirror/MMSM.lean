import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Real.Basic

/-!
# MMSM B-Tier spine

One module carries the complete logical chain: native exact-readout soundness,
finite-window or fixed-law action coverage, and the all-dimensional assembly.
The PDE and probability estimates remain explicit providers.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v w

inductive Domain where
  | torus
  | wholeSpace

structure Case where
  dimension : Nat
  dimensionAtLeastTwo : 2 ≤ dimension
  domain : Domain

abbrev RealViscosity := {ν : ℝ // 0 < ν}

/-- Selected global witnesses, exact initial readout, and ordinary regularity
for one dimension/domain/viscosity cell. -/
structure Model (D : Type u) where
  Witness : Type v
  trace : Witness → D
  regular : Set D

def Model.admitted {D : Type u} (M : Model D) : Set D := Set.range M.trace

/-- Load-bearing native order: M4 → M3 → M1/M2 → selected global model. -/
structure NativeSpine {D : Type u} (M : Model.{u,v} D) : Prop where
  m4 : Prop
  m3 : Prop
  m1m2 : Prop
  global : Prop
  m4Evidence : m4
  readout : m4 → m3
  represent : m3 → m1m2
  globalize : m1m2 → global
  sound : global → M.admitted ⊆ M.regular

theorem NativeSpine.soundness {D : Type u} {M : Model.{u,v} D}
    (S : NativeSpine M) : M.admitted ⊆ M.regular :=
  S.sound (S.globalize (S.represent (S.readout S.m4Evidence)))

/-- Sound exact admission with probability one under the fixed law. -/
def FrontierAt {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model D) : Prop :=
  MeasurableSet M.admitted ∧ M.admitted ⊆ M.regular ∧ μ M.admitted = 1

/-- Transfer full mass across a null gap. -/
theorem full_of_null_gap {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] {W A : Set D}
    (hW : μ W = 1) (hgap : μ (W \ A) = 0) : μ A = 1 := by
  classical
  have hsub : W ⊆ A ∪ (W \ A) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr ⟨hx, ha⟩
  apply le_antisymm prob_le_one
  calc
    1 = μ W := hW.symm
    _ ≤ μ (A ∪ (W \ A)) := measure_mono hsub
    _ ≤ μ A + μ (W \ A) := by apply measure_union_le
    _ = μ A := by rw [hgap, add_zero]

/-- A proved frontier separates the physical and representation exceptions. -/
theorem frontier_null_exceptions {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (h : FrontierAt μ M) :
    μ M.regularᶜ = 0 ∧ μ (M.regular \ M.admitted) = 0 := by
  obtain ⟨hA, hs, hfull⟩ := h
  have hcompl : μ M.admittedᶜ = 0 := (prob_compl_eq_zero_iff hA).2 hfull
  constructor
  · apply measure_mono_null _ hcompl
    intro a ha hadmitted
    exact ha (hs hadmitted)
  · apply measure_mono_null _ hcompl
    intro a ha
    exact ha.2

/-! ## Finite-window route -/

/-- Finite-horizon witnesses with trace-preserving shortening. -/
structure Windows (D : Type u) where
  Witness : Nat → Type v
  trace : ∀ n, Witness n → D
  shorten : ∀ {m n}, m ≤ n → ∀ ⦃a : D⦄,
    (∃ x, trace n x = a) → ∃ x, trace m x = a

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

def HasTrace (n : Nat) (a : D) : Prop := ∃ x, W.trace n x = a

def admitted (n : Nat) : Set D := Set.range (W.trace n)

def allAdmitted : Set D := ⋂ n, W.admitted n

theorem admitted_antitone : Antitone W.admitted :=
  fun _ _ hmn _ ha => W.shorten hmn ha

/-- Exact selected realization of every common all-window trace. -/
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

variable {D : Type u} (W : Windows.{u,v} D)

abbrev Cost := ∀ m, W.Witness m → Nat

/-- Traces represented by a witness whose finite certificate cost is at most
`k` on horizon `m`. -/
def finiteTraces (c : Cost W) (m k : Nat) : Set D :=
  {a | ∃ x, W.trace m x = a ∧ c m x ≤ k}

theorem finiteTraces_mono (c : Cost W) (m : Nat) :
    Monotone (finiteTraces W c m) := by
  intro i j hij a ha
  change ∃ x, W.trace m x = a ∧ c m x ≤ i at ha
  change ∃ x, W.trace m x = a ∧ c m x ≤ j
  rcases ha with ⟨x, hx, hk⟩
  exact ⟨x, hx, hk.trans hij⟩

/-- Finite certificate budgets exhaust the actual horizon trace image. -/
theorem finiteTraces_exhaust (c : Cost W) (m : Nat) :
    (⋃ k, finiteTraces W c m k) = W.admitted m := by
  ext a
  constructor
  · intro ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    change ∃ x, W.trace m x = a ∧ c m x ≤ k at hk
    rcases hk with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨c m x, ⟨x, hx, Nat.le_refl _⟩⟩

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
    (μ : Measure D) (M : Model.{u,w} D) : Prop where
  support : Set D
  full : μ support = 1
  gap : μ (support \ M.admitted) = 0

theorem windowRoute_of_sections [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model.{u,w} D)
    (c : Cost W)
    (hS : ∀ m k, MeasurableSet (finiteTraces W c m k))
    (hcover : ∀ m, (⨆ k, μ (finiteTraces W c m k)) = 1)
    (hgap : μ (W.allAdmitted \ M.admitted) = 0) :
    WindowRoute μ M := by
  refine ⟨W.allAdmitted, ?_, hgap⟩
  rw [window_mass W μ c hS]
  simp [hcover]

theorem null_gap_of_realization [MeasurableSpace D]
    (μ : Measure D) (M : Model.{u,w} D)
    (R : W.Realization M.trace) :
    μ (W.allAdmitted \ M.admitted) = 0 := by
  have hEq : W.allAdmitted = M.admitted := by
    symm
    simpa [Model.admitted] using W.range_global_eq_allAdmitted R
  rw [hEq]
  simp

/-! ## Fixed-law action route -/

/-- Minimal conclusion of the physical-action branch. -/
structure ActionRoute {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model.{u,v} D) : Prop where
  physicalFailureNull : μ M.regularᶜ = 0
  representationGapNull : μ (M.regular \ M.admitted) = 0

/-- Convert cutoff-event nullity into the minimal action contract. -/
theorem actionRoute_of_cutoffs {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model.{u,v} D)
    (B : Nat → Nat → D → ℝ≥0∞)
    (hbreak : M.regularᶜ ⊆ (⋃ m, {a | (⨆ n, B m n a) = ∞}))
    (hnull : ∀ m, μ {a | (⨆ n, B m n a) = ∞} = 0)
    (hlift : μ (M.regular \ M.admitted) = 0) :
    ActionRoute μ M :=
  ⟨measure_mono_null hbreak (measure_iUnion_null hnull), hlift⟩

/-- Exactly one coverage contract is consumed by the capstone. -/
inductive CoverageRoute {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model.{u,v} D) : Prop where
  | window (route : WindowRoute μ M)
  | action (route : ActionRoute μ M)

theorem CoverageRoute.fullMass {D : Type u} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ] {M : Model.{u,v} D}
    (route : CoverageRoute μ M) : μ M.admitted = 1 := by
  cases route with
  | window h =>
      exact full_of_null_gap μ h.full h.gap
  | action h =>
      have hreg : μ M.regular = 1 :=
        full_of_null_gap μ measure_univ (by simpa using h.physicalFailureNull)
      exact full_of_null_gap μ hreg h.representationGapNull

theorem frontier_of_route {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model.{u,v} D)
    (hA : MeasurableSet M.admitted)
    (hs : M.admitted ⊆ M.regular)
    (route : CoverageRoute μ M) : FrontierAt μ M :=
  ⟨hA, hs, route.fullMass⟩

/-! ## All-dimensional assembly -/

variable (D : Case → Type u) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i))
variable (M : ∀ i, RealViscosity → Model.{u,v} (D i))

/-- MMSM in every finite dimension at least two, on both registered domains,
for every positive viscosity. -/
def MMSM : Prop :=
  ∀ (i : Case) (ν : RealViscosity), FrontierAt (μ i) (M i ν)

/-- Assemble the final B-Tier spine from native soundness and one coverage
route for every quantified cell. -/
theorem MMSM_of_routes
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (route : ∀ i ν, CoverageRoute (μ i) (M i ν)) :
    MMSM D μ M := by
  intro i ν
  exact frontier_of_route (μ i) (M i ν) (hA i ν)
    (NativeSpine.soundness (native i ν)) (route i ν)

/-- The same assembly exposes the physical and representation exceptions. -/
theorem MMSM_with_exceptions
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (route : ∀ i ν, CoverageRoute (μ i) (M i ν)) :
    MMSM D μ M ∧
      ∀ i ν,
        (μ i) (M i ν).regularᶜ = 0 ∧
        (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 := by
  have hall : MMSM D μ M := MMSM_of_routes D μ M native hA route
  exact ⟨hall, fun i ν => frontier_null_exceptions (μ i) (M i ν) (hall i ν)⟩

end BTierLeanTreeMirror.MMSM
