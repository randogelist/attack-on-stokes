import MMSMQuantumExclusion.Spine.Selection
import Mathlib.Data.Nat.Find

/-!
BX27–BX28. Decode finite windows from a countable test family. The reference
index labels a certificate. The exact initial trace is always the datum tested.
-/

noncomputable section
open Set BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped Classical
set_option autoImplicit false

namespace MMSMQuantumExclusion

universe u w

variable {D : Type u} (F : CertificateFamily D)

/-- The paper's trial j+1 has Lean index j. -/
structure Hit (n : ℕ) where
  datum : D
  index : ℕ
  passed : datum ∈ F.region n index

def firstHit (n : ℕ) (a : D) (ha : a ∈ F.horizon n) : Hit F n := by
  have he : ∃ j, a ∈ F.region n j := Set.mem_iUnion.mp ha
  exact ⟨a, Nat.find he, Nat.find_spec he⟩

theorem firstHit_le_iff (n : ℕ) (a : D) (ha : a ∈ F.horizon n) (N : ℕ) :
    (firstHit F n a ha).index ≤ N ↔ a ∈ F.prefix n N := by
  have he : ∃ j, a ∈ F.region n j := Set.mem_iUnion.mp ha
  exact Nat.find_le_iff he N

def origin : Time := ⟨0, le_rfl⟩

/-- Supply the local solution and uniqueness on overlaps, including the
initial state of the corrected physical solution. -/
structure Decoder where
  State : Type w
  start : D → State
  injective : Function.Injective start
  solve : ∀ n, Hit F n → Time → State
  at_origin : ∀ n x, solve n x origin = start x.datum
  consistent : ∀ m n (x : Hit F m) (y : Hit F n),
    x.datum = y.datum → ∀ t, OnWindow m t → OnWindow n t →
      solve m x t = solve n y t

variable {U : Evolution D} {ν : MMSM.RealViscosity}

theorem horizon_eq (n : ℕ) (hcal : U.Calibrated ν)
    (hex : F.SoundComplete (U.action ν)) :
    F.horizon n = U.survives n :=
  (hex n).trans (U.finite_eq hcal n)

def hitWindows (h : U.Calibrated ν) (hc : F.SoundComplete (U.action ν)) : MMSM.Windows.{u,u} D where
  Witness := Hit F
  trace := fun _ x => x.datum
  shorten := by
    intro m n hmn a ha
    obtain ⟨x, hx⟩ := ha
    have han : a ∈ F.horizon n := by
      rw [← hx]
      exact Set.mem_iUnion.mpr ⟨x.index, x.passed⟩
    have ham : a ∈ F.horizon m := by
      rw [horizon_eq F n h hc] at han
      rw [horizon_eq F m h hc]
      exact U.survives_antitone hmn han
    exact ⟨firstHit F m a ham, rfl⟩

variable (h : U.Calibrated ν) (hc : F.SoundComplete (U.action ν))

/-- Every passing trial and only such a trial contributes to this budget. -/
theorem finiteTraces_eq_prefix (n N : ℕ) :
    MMSM.finiteTraces (hitWindows F h hc) (fun m (x : Hit F m) => x.index) n N =
      F.prefix n N := by
  ext a
  change (∃ x : Hit F n, x.datum = a ∧ x.index ≤ N) ↔ _
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x.index, hx, x.passed⟩
  · rintro ⟨j, hj, ha⟩
    exact ⟨⟨a, j, ha⟩, rfl, hj⟩

variable (B : Decoder.{u,w} F)

/-- This instantiates the abstract chart constructor using only local
solvers and the two finite-horizon identifications. -/
def fromCatalogue (h : U.Calibrated ν) (hc : F.SoundComplete (U.action ν))
    (B : Decoder.{u,w} F) : Charts.{u,u,w} U where
  W := hitWindows F h hc
  State := B.State
  decode := B.solve
  sound := by
    intro n x
    change x.datum ∈ U.survives n
    rw [← horizon_eq F n h hc]
    exact Set.mem_iUnion.mpr ⟨x.index, x.passed⟩
  center := by
    intro n a ha
    have hp : a ∈ F.horizon n := by
      rw [horizon_eq F n h hc]
      exact ha
    exact firstHit F n a hp
  read_center := fun _ _ _ => rfl
  overlap := B.consistent

theorem decoded_origin (z : (fromCatalogue F h hc B).Global) :
    z.path origin = B.start z.initial := by
  have ht : OnWindow 0 origin := by
    change (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ)
    exact Nat.cast_nonneg _
  have hx : (z.slab 0).datum = z.initial := z.trace_eq 0
  exact (z.matches_on 0 origin ht).trans
    ((B.at_origin 0 (z.slab 0)).trans (congrArg B.start hx))

/-- The state path determines its initial datum and conversely. -/
theorem decoded_eq_iff (x y : (fromCatalogue F h hc B).Global) :
    x.path = y.path ↔ x.initial = y.initial := by
  constructor
  · intro he
    apply B.injective
    exact (decoded_origin F h hc B x).symm.trans
      ((congrFun he origin).trans (decoded_origin F h hc B y))
  · exact (fromCatalogue F h hc B).path_unique x y

end MMSMQuantumExclusion
end
