import MMSMQuantumExclusion.Spine.Action
import Spine.Bridges.DomainFrechetIsomorphism
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! MM01–02. Actual measured initial data. The periodic topology is the
uniform topology on every jet. In particular it is not the inherited
pointwise topology on a function space. -/

noncomputable section
open MeasureTheory BTierLeanTreeMirror ModifiedNSE
open AttackOnStokes.Bridges
set_option autoImplicit false

namespace MMSMPhysical

abbrev TorusCore (d : ℕ) := ↥(D2_TORUS.physicalSpace d)
abbrev WholeCore (d : ℕ) := ↥(DomainFrechetIsomorphism.solenoidalSchwartz d)

def Data : MMSM.Case → Type
  | (d, .torus) => TorusCore d.val
  | (d, .wholeSpace) => WholeCore d.val

instance dataAdd : ∀ i : MMSM.Case, AddCommGroup (Data i)
  | (d, .torus) => inferInstanceAs (AddCommGroup (TorusCore d.val))
  | (d, .wholeSpace) => inferInstanceAs (AddCommGroup (WholeCore d.val))

instance dataModule : ∀ i : MMSM.Case, Module ℝ (Data i)
  | (d, .torus) => inferInstanceAs (Module ℝ (TorusCore d.val))
  | (d, .wholeSpace) => inferInstanceAs (Module ℝ (WholeCore d.val))

instance dataTopology : ∀ i : MMSM.Case, TopologicalSpace (Data i)
  | (d, .torus) => D2_TORUS.physicalTopology d.val
  | (d, .wholeSpace) => inferInstanceAs (TopologicalSpace (WholeCore d.val))

instance dataMeasurable (i : MMSM.Case) : MeasurableSpace (Data i) := borel (Data i)
instance dataBorel (i : MMSM.Case) : BorelSpace (Data i) := ⟨rfl⟩

/-- Continuity of translations in the topology used for Gaussian support.
The periodic branch uses the actual jet topology and its subtraction rule. -/
theorem periodic_add (d : ℕ) :
    letI : TopologicalSpace (TorusCore d) := D2_TORUS.physicalTopology d
    ContinuousAdd (TorusCore d) := by
  letI : TopologicalSpace (TorusCore d) := D2_TORUS.physicalTopology d
  let J := fun v : TorusCore d => fun w j => D2_TORUS.jetMap v w j
  have hi : Topology.IsInducing J := ⟨rfl⟩
  have hadd (x y : TorusCore d) : J (x + y) = J x + J y := by
    funext w j
    have h := D2_TORUS.jetMap_sub (DomainFrechetIsomorphism.coordinatePrimes d)
      (x + y) y w j
    rw [add_sub_cancel_right] at h
    exact sub_eq_iff_eq_add.mp h.symm
  constructor
  apply hi.continuous_iff.mpr
  change Continuous (fun p : TorusCore d × TorusCore d => J (p.1 + p.2))
  simp only [hadd]
  exact (hi.continuous.comp continuous_fst).add (hi.continuous.comp continuous_snd)

instance dataContinuousAdd (i : MMSM.Case) : ContinuousAdd (Data i) := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact periodic_add d.val
  | wholeSpace => exact inferInstanceAs (ContinuousAdd (WholeCore d.val))

def periodicInput {d : ℕ} (a : TorusCore d) : Physical.Field d := a.val

theorem periodic_admissible {d : ℕ} (a : TorusCore d) :
    Periodic.Admissible (periodicInput a) :=
  a.property

def wholeInput {d : ℕ} (a : WholeCore d) : Euclidean.Datum d where
  value := a.val
  divergence_free := (DomainFrechetIsomorphism.mem_solenoidalSchwartz a.val).mp a.property

theorem whole_injective (d : ℕ) : Function.Injective (@wholeInput d) := by
  intro a b hab
  exact Subtype.ext (congrArg (fun z : Euclidean.Datum d => z.value) hab)

def SpaceField : MMSM.Case → Type
  | (d, .torus) => Physical.Field d.val
  | (d, .wholeSpace) => Euclidean.Field d.val

def ScalarField : MMSM.Case → Type
  | (d, .torus) => Periodic.Torus d.val → ℝ
  | (d, .wholeSpace) => Euclidean.Space d.val → ℝ

def initial : ∀ i : MMSM.Case, Data i → SpaceField i
  | (d, .torus), a => periodicInput (d := d.val) a
  | (d, .wholeSpace), a =>
      fun x : Euclidean.Space d.val => (wholeInput (d := d.val) a).value x

theorem initial_injective (i : MMSM.Case) : Function.Injective (initial i) := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus =>
    change Function.Injective (@periodicInput d.val)
    intro a b hab
    exact Subtype.ext hab
  | wholeSpace =>
    change Function.Injective
      (fun (a : WholeCore d.val) (x : Euclidean.Space d.val) => (wholeInput a).value x)
    intro a b hab
    exact Subtype.ext (SchwartzMap.ext (fun x => congrFun hab x))

/-- This predicate has no reference to a selection, graph or law. -/
def Regular : ∀ i : MMSM.Case, MMSM.RealViscosity → Set (Data i)
  | (d, .torus), ν => {a | Periodic.Regular ν.val (periodicInput (d := d.val) a)}
  | (d, .wholeSpace), ν => {a | Euclidean.Regular ν.val (wholeInput (d := d.val) a)}

end MMSMPhysical
end
