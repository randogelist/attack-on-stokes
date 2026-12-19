import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGridApprox
import Mathlib.Data.Finset.Union

/-!
# Shared refinements for consecutive BX-15 tests

The target cutoff of the first comparison is too large to trigger
the second comparison directly. Recover the exact covers first.
One can then use a single table of intermediate readings and test
every intermediate candidate on the same grids.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Classical

variable {D H T : StripLFamily} {d : GridSamples D} {a : GridSamples H} {b : GridSamples T}

theorem SamplePass.mono {L : H.Object} {k n : ℕ} {hk : 3 ≤ k} {A B : Finset T.Object}
    (h : SamplePass a b L k hk A n) (hAB : A ⊆ B) : SamplePass a b L k hk B n := by
  intro z hz hs
  obtain ⟨g, hg, ht⟩ := h z hz hs
  exact ⟨g, hAB hg, ht⟩

theorem EventualApproxCover.block (h : EventualApproxCover a b) (I : Finset H.Object)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ B : Finset T.Object, ∀ᶠ n : ℕ in atTop, ∀ L ∈ I, SamplePass a b L k hk B n := by
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice (fun L => h L k hk)
  have he : ∀ᶠ n : ℕ in atTop, ∀ L ∈ I, SamplePass a b L k hk (P L) n :=
    (eventually_all_finset I).mpr fun L _ => hP L
  exact ⟨I.biUnion P, he.mono fun _ hn L hL =>
    (hn L hL).mono (Finset.subset_biUnion_of_mem P hL)⟩

/-- Each finite request includes arbitrary intermediate objects J.
The first list A must include J, and *all* its members must pass the
second test with a single list B, including those added for I. -/
def JointGrids (d : GridSamples D) (a : GridSamples H) (b : GridSamples T) : Prop :=
  ∀ (I : Finset D.Object) (J : Finset H.Object) (k : ℕ) (hk : 3 ≤ k),
    ∃ A : Finset H.Object, J ⊆ A ∧ ∃ B : Finset T.Object, ∃ᶠ n : ℕ in atTop,
      (∀ x ∈ I, SamplePass d a x k hk A n) ∧ (∀ L ∈ A, SamplePass a b L k hk B n)

theorem joint_grids_iff (d : GridSamples D) (a : GridSamples H) (b : GridSamples T) :
    JointGrids d a b ↔ ApproxCover a b ∧ ApproxCover d a := by
  constructor
  · intro h
    constructor
    · intro L k hk
      obtain ⟨A, hA, B, hB⟩ := h ∅ {L} k hk
      exact ⟨B, hB.mono fun _ hn => hn.2 L (hA (Finset.mem_singleton_self L))⟩
    · intro x k hk
      obtain ⟨A, _, _, hA⟩ := h {x} ∅ k hk
      exact ⟨A, hA.mono fun _ hn => hn.1 x (Finset.mem_singleton_self x)⟩
  · rintro ⟨h₁, h₂⟩ I J k hk
    obtain ⟨P, hP⟩ := (h₂.replace d a).block I k hk
    obtain ⟨B, hB⟩ := (h₁.replace a b).block (J ∪ P) k hk
    refine ⟨J ∪ P, Finset.subset_union_left, B, ((hP.and hB).mono ?_).frequently⟩
    exact fun _ hn => ⟨fun x hx => (hn.1 x hx).mono Finset.subset_union_right, hn.2⟩

/-- A direct test from the first to the last family is possible after
passing through the exact covers. Its finite lists can be different. -/
theorem JointGrids.direct (h : JointGrids d a b) : EventualApproxCover d b := by
  obtain ⟨h₁, h₂⟩ := (joint_grids_iff d a b).mp h
  exact d.eventual_of_cover b
    ((GridSamples.cover_of_frequent h₂).trans (GridSamples.cover_of_frequent h₁))

theorem selected_joint_iff (V : GrandValues selectedFamilies.grand)
    (d : GridSamples trivialHeckeSector) (a : GridSamples selectedFamilies.hecke)
    (b : GridSamples V.family) :
    JointGrids d a b ↔
      ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) ∧
      ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  (joint_grids_iff d a b).trans
    (and_congr (selected_approx_iff_cover V a b)
      ((approx_iff_cover d a).trans (literalCover_iff_trivialSector _).symm))

def selected_joint_providers (V : GrandValues selectedFamilies.grand)
    {d : GridSamples trivialHeckeSector} {a : GridSamples selectedFamilies.hecke}
    {b : GridSamples V.family} (h : JointGrids d a b)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies where
  hecke := ((selected_joint_iff V d a b).mp h).1
  dedekind := ((selected_joint_iff V d a b).mp h).2
  classField := h3

#print axioms joint_grids_iff
#print axioms JointGrids.direct
#print axioms selected_joint_iff
#print axioms selected_joint_providers

end Secondgen.Admission.OddURH.WX01

end
