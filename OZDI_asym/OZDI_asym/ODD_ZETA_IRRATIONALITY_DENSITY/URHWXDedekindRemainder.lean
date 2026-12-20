import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindCyclotomic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.DiscreteSubset

/-!
# WX-02. Remove shared Dirichlet marks one box at a time

A single extra label suffices in each compact box. It represents the
zeta function of a cyclotomic field at one factorial level, chosen before
refinement. Only the diagonal test may turn this label into a selected
witness. No identification of the auxiliary family with H is made.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Tower

open Filter TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

variable {H : StripLFamily}

/-- The exact remaining pointwise obligation, even for an object
that has both shared and unshared zeros. -/
def Outside (H : StripLFamily) : Prop :=
  ∀ d : LiteralDedekindValue, ∀ z : ℂ, InCriticalStrip z → d.val z = 0 →
    ¬ Shared z → ∃ L : H.Object, H.value L z = 0

def augmented (H : StripLFamily) (n : ℕ) : StripLFamily where
  Object := Option H.Object
  value := fun a => a.elim (stage n).val H.value
  holomorphic := by
    intro a
    cases a with
    | none => exact trivialHeckeSector.holomorphic (stage n)
    | some L => exact H.holomorphic L
  nonzero := by
    intro a
    cases a with
    | none => exact trivialHeckeSector.nonzero (stage n)
    | some L => exact H.nonzero L

theorem augmented_iff (H : StripLFamily) (n : ℕ) (z : ℂ) :
    (∃ L : (augmented H n).Object, (augmented H n).value L z = 0) ↔
      (stage n).val z = 0 ∨ ∃ L : H.Object, H.value L z = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    change Option H.Object at L
    cases L with
    | none => exact .inl hL
    | some L => exact .inr ⟨L, hL⟩
  · rintro (hz | ⟨L, hL⟩)
    · exact ⟨none, hz⟩
    · exact ⟨some L, hL⟩

theorem finite_box_zeros (d : LiteralDedekindValue) {k : ℕ} (hk : 3 ≤ k) :
    {z ∈ Grid.box k | d.val z = 0}.Finite := by
  have ha : AnalyticOnNhd ℂ d.val Grid.strip :=
    (trivialHeckeSector.holomorphic d).analyticOnNhd Grid.strip_open
  have hc : IsPreconnected Grid.strip :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hn : ¬ Set.EqOn d.val 0 Grid.strip := by
    obtain ⟨z, hs, hz⟩ := trivialHeckeSector.nonzero d
    exact fun h => hz (h hs)
  have he : ∀ᶠ z in codiscreteWithin Grid.strip, d.val z ≠ 0 :=
    (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected hc).resolve_left hn
  have hu : {z | d.val z ≠ 0} ∈ codiscreteWithin (Grid.box k) :=
    he.filter_mono (codiscreteWithin_mono (Grid.box_subset hk))
  apply ((Grid.compact_box k).finite_sdiff_of_mem_codiscreteWithin hu).subset
  exact fun _ hz => ⟨hz.1, fun h => h hz.2⟩

/-- All sufficiently late levels work for this box, even when the
primitive witnesses have different conductors. -/
theorem Outside.stable (h : Outside H) (d : LiteralDedekindValue) {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, Grid.UniformOn d.val (augmented H n) (Grid.box k) := by
  have hit : ∀ᶠ n : ℕ in atTop, ∀ z ∈ {s ∈ Grid.box k | d.val s = 0},
      ∃ L : (augmented H n).Object, (augmented H n).value L z = 0 := by
    apply (eventually_all_finite (finite_box_zeros d hk)).mpr
    intro z hz
    have hs : InCriticalStrip z := Grid.box_subset hk hz.1
    by_cases hχ : Shared z
    · filter_upwards [hχ.persists hs] with n hn
      exact (augmented_iff H n z).mpr (.inl hn)
    · exact Eventually.of_forall fun n => (augmented_iff H n z).mpr (.inr (h d z hs hz.2 hχ))
  have ha : AnalyticOnNhd ℂ d.val Grid.strip :=
    (trivialHeckeSector.holomorphic d).analyticOnNhd Grid.strip_open
  have hne : ∃ z ∈ Grid.strip, d.val z ≠ 0 := trivialHeckeSector.nonzero d
  filter_upwards [hit] with n hn
  exact Grid.uniform_of_cover (Grid.compact_box k) (Grid.box_subset hk) ha hne
    (fun z hz hzero => hn z ⟨hz, hzero⟩)

/-- One fixed cyclotomic level, one fixed finite set of actual labels
and arbitrarily fine successful grids. The extra label is optional. -/
def BoxTest (H : StripLFamily) (d : LiteralDedekindValue) : Prop :=
  ∀ k : ℕ, ∀ hk : 3 ≤ k, ∃ n : ℕ,
    Grid.Frequent d.val (augmented H n) (Grid.boxMesh k hk)

def Remainder (H : StripLFamily) : Prop :=
  ∀ d : LiteralDedekindValue, BoxTest H d

theorem outside_iff_remainder (H : StripLFamily) : Outside H ↔ Remainder H := by
  constructor
  · intro h d k hk
    obtain ⟨n, hn⟩ := (h.stable d hk).exists
    exact ⟨n, (hn.eventual (Grid.boxMesh k hk)).frequent⟩
  · intro h d z hs hz hχ
    obtain ⟨k, hk, hzk⟩ := Grid.mem_box hs
    obtain ⟨n, hn⟩ := h d k hk
    have hd : DifferentiableAt ℂ d.val z :=
      (trivialHeckeSector.holomorphic d).differentiableAt (Grid.strip_open.mem_nhds hs)
    have hit := hn.witness (Grid.box_subset hk) hzk hd hz
    exact ((augmented_iff H n z).mp hit).resolve_left fun he => hχ (shared_of_stage n hs he)

/-- A single field level may already handle all the zeros of d.
This test is sufficient, while BoxTest only needs one level per box. -/
def Captured (d : LiteralDedekindValue) : Prop :=
  ∃ n : ℕ, ∀ z : ℂ, InCriticalStrip z → d.val z = 0 → (stage n).val z = 0

theorem Captured.boxTest {d : LiteralDedekindValue} (h : Captured d) (H : StripLFamily) :
    BoxTest H d := by
  obtain ⟨n, hn⟩ := h
  intro k hk
  have ha : AnalyticOnNhd ℂ d.val Grid.strip :=
    (trivialHeckeSector.holomorphic d).analyticOnNhd Grid.strip_open
  have hne : ∃ z ∈ Grid.strip, d.val z ≠ 0 := trivialHeckeSector.nonzero d
  have hu : Grid.UniformOn d.val (augmented H n) (Grid.box k) :=
    Grid.uniform_of_cover (Grid.compact_box k) (Grid.box_subset hk) ha hne
      (fun z hz hzero => ⟨none, hn z (Grid.box_subset hk hz) hzero⟩)
  exact ⟨n, (hu.eventual (Grid.boxMesh k hk)).frequent⟩

theorem split_iff (H : StripLFamily) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked ↔
      Diagonal H ∧ Remainder H := by
  rw [← outside_iff_remainder, diagonal_iff]
  constructor
  · intro h
    refine ⟨WX03.Cyclotomic.primitive_cover.trans h, ?_⟩
    intro d z hs hz _
    obtain ⟨L, _, hL⟩ := h d z ⟨hs, hz⟩
    exact ⟨L, hL⟩
  · rintro ⟨hχ, hrest⟩ d z hz
    change LiteralDedekindValue at d
    change InCriticalStrip z ∧ d.val z = 0 at hz
    by_cases he : Shared z
    · obtain ⟨D, hD⟩ := he
      exact hχ D z ⟨hz.1, hD⟩
    · obtain ⟨L, hL⟩ := hrest d z hz.1 hz.2 he
      exact ⟨L, hz.1, hL⟩

/-- For a captured value the auxiliary field label can be discharged
using just the diagonal input. The output belongs to the original H. -/
theorem Diagonal.captured (h : Diagonal H) {d : LiteralDedekindValue} (hd : Captured d)
    {z : ℂ} (hs : InCriticalStrip z) (hz : d.val z = 0) :
    ∃ L : H.Object, H.value L z = 0 := by
  obtain ⟨n, hn⟩ := hd
  obtain ⟨D, hD⟩ := shared_of_stage n hs (hn z hs hz)
  obtain ⟨L, _, hL⟩ := h.cover D z ⟨hs, hD⟩
  exact ⟨L, hL⟩

theorem selected_split_h2 (hχ : Diagonal selectedFamilies.hecke)
    (hr : Remainder selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  (split_iff selectedFamilies.hecke).mpr ⟨hχ, hr⟩

#print axioms finite_box_zeros
#print axioms Outside.stable
#print axioms outside_iff_remainder
#print axioms Captured.boxTest
#print axioms split_iff
#print axioms Diagonal.captured
#print axioms selected_split_h2

end Secondgen.Admission.OddURH.WX02.Tower

end
