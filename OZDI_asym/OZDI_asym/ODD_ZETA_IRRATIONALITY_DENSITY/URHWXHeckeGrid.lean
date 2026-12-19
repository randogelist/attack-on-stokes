import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindBoxes
import LanglandsAssembly.PoissonLelongTopLevel

/-!
# WX-01 / WX-I01. The fixed finite lists of BX-15

Use the same rectangles, vertices and thresholds as WX-02. A list is
chosen for one source object and one box. Different zeros of that object
may have different witnesses in the list. Only strip marks are compared.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel WX02.Grid
open scoped Topology

/-- In each box a fixed finite set of targets works on cofinally many grids. -/
def GridCover (H T : StripLFamily) : Prop :=
  ∀ L : H.Object, ∀ k : ℕ, ∀ hk : 3 ≤ k, Frequent (H.value L) T (boxMesh k hk)

def EventualGridCover (H T : StripLFamily) : Prop :=
  ∀ L : H.Object, ∀ k : ℕ, ∀ hk : 3 ≤ k, Eventual (H.value L) T (boxMesh k hk)

variable {H T : StripLFamily}

theorem eventual_grids_of_cover (h : ZeroCover H.marked T.marked) : EventualGridCover H T := by
  intro L k hk
  have ha : AnalyticOnNhd ℂ (H.value L) strip :=
    (H.holomorphic L).analyticOnNhd strip_open
  refine (uniform_of_cover (H := T) (compact_box k) (box_subset hk) ha (H.nonzero L)
    ?_).eventual (boxMesh k hk)
  intro z hz he
  obtain ⟨g, _, hg⟩ := h L z ⟨box_subset hk hz, he⟩
  exact ⟨g, hg⟩

theorem EventualGridCover.frequent (h : EventualGridCover H T) : GridCover H T :=
  fun L k hk => (h L k hk).frequent

theorem GridCover.cover (h : GridCover H T) : ZeroCover H.marked T.marked := by
  intro L z hz
  change InCriticalStrip z ∧ H.value L z = 0 at hz
  obtain ⟨k, hk, hzk⟩ := mem_box hz.1
  have hd : DifferentiableAt ℂ (H.value L) z :=
    (H.holomorphic L).differentiableAt (strip_open.mem_nhds hz.1)
  obtain ⟨g, hg⟩ := (h L k hk).witness (box_subset hk) hzk hd hz.2
  exact ⟨g, hz.1, hg⟩

theorem grid_iff_cover (H T : StripLFamily) : GridCover H T ↔ ZeroCover H.marked T.marked :=
  ⟨GridCover.cover, fun h => (eventual_grids_of_cover h).frequent⟩

theorem eventual_grid_iff_cover (H T : StripLFamily) :
    EventualGridCover H T ↔ ZeroCover H.marked T.marked :=
  ⟨fun h => h.frequent.cover, eventual_grids_of_cover⟩

/-- Centered functions for the Grand data. For coverage only the mark
equivalence inside the open strip is required. -/
structure GrandValues (F : LanglandsFamily) where
  W : F.Datum → ℂ → ℂ
  entire : ∀ g, Differentiable ℂ (W g)
  nonzero : ∀ g, ∃ z, W g z ≠ 0
  marks : ∀ g s, InCriticalStrip s → (F.nontrivialZero g s ↔ W g (PoissonLelong.center s) = 0)

namespace GrandValues

variable {F : LanglandsFamily}

private theorem center_eq (s : ℂ) : PoissonLelong.center s = s - 1/2 := by
  apply Complex.ext <;> norm_num [PoissonLelong.center]

private theorem centered_entire (V : GrandValues F) (g : F.Datum) :
    Differentiable ℂ (fun s => V.W g (PoissonLelong.center s)) := by
  simp only [center_eq]
  exact (V.entire g).comp (differentiable_id.sub_const ((1 : ℂ) / 2))

/-- The nonzero point supplied by the adapter need not be in the strip. -/
private theorem centered_nonzero (V : GrandValues F) (g : F.Datum) :
    ∃ s, InCriticalStrip s ∧ V.W g (PoissonLelong.center s) ≠ 0 := by
  by_contra hn
  let f := fun s => V.W g (PoissonLelong.center s)
  have hm : InCriticalStrip ((1 : ℂ) / 2) := by norm_num [InCriticalStrip]
  have he : f =ᶠ[𝓝 ((1 : ℂ) / 2)] (fun _ => (0 : ℂ)) := by
    filter_upwards [strip_open.mem_nhds hm] with s hs
    by_contra h
    exact hn ⟨s, hs, h⟩
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    (V.centered_entire g).differentiableOn.analyticOnNhd isOpen_univ
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ :=
    (differentiableOn_const _).analyticOnNhd isOpen_univ
  obtain ⟨z, hz⟩ := V.nonzero g
  apply hz
  simpa only [f, center_eq, add_sub_cancel_right] using
    congrFun (ha.eq_of_eventuallyEq hb he) (z + 1/2)

def family (V : GrandValues F) : StripLFamily where
  Object := F.Datum
  value := fun g s => V.W g (PoissonLelong.center s)
  holomorphic := fun g => (V.centered_entire g).differentiableOn
  nonzero := V.centered_nonzero

theorem cover_iff (V : GrandValues F) (H : StripLFamily) :
    ZeroCover H.marked V.family.marked ↔ ZeroCover H.marked (grandMarked F) := by
  constructor
  · intro h L s hs
    obtain ⟨g, _, hg⟩ := h L s hs
    exact ⟨g, (V.marks g s hs.1).mpr hg⟩
  · intro h L s hs
    obtain ⟨g, hg⟩ := h L s hs
    exact ⟨g, hs.1, (V.marks g s hs.1).mp hg⟩

def ofAdapter (G : GlobalPLSIAdapter F.nontrivialZero) : GrandValues F where
  W := fun g => (G.data g).F
  entire := fun g => (G.analytic g).entire
  nonzero := fun g => (G.analytic g).nonzero
  marks := by
    intro g s _
    refine ⟨G.zero_readout g s, fun hz => ?_⟩
    obtain ⟨t, ht, he⟩ := G.no_extra_zeros g (PoissonLelong.center s) hz
    rw [center_eq, center_eq] at he
    have hst : s = t := by
      simpa only [sub_add_cancel] using congrArg (fun w : ℂ => w + 1/2) he
    exact hst.symm ▸ ht

end GrandValues

abbrev grandGridFamily (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero) :=
  (GrandValues.ofAdapter (F := selectedFamilies.grand) G).family

section Selected

variable (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)

theorem selected_grid_iff_cover :
    GridCover selectedFamilies.hecke (grandGridFamily G) ↔
      ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  (grid_iff_cover _ _).trans
    ((GrandValues.ofAdapter (F := selectedFamilies.grand) G).cover_iff _)

theorem selected_eventual_grid_iff_cover :
    EventualGridCover selectedFamilies.hecke (grandGridFamily G) ↔
      ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  (eventual_grid_iff_cover _ _).trans
    ((GrandValues.ofAdapter (F := selectedFamilies.grand) G).cover_iff _)

theorem selected_grid_cover (h : GridCover selectedFamilies.hecke (grandGridFamily G)) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) :=
  (selected_grid_iff_cover G).mp h

theorem selected_grid_dedekind_cover (h : GridCover selectedFamilies.hecke (grandGridFamily G))
    (h2 : WX02.GridMatches selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) (grandMarked selectedFamilies.grand) :=
  (WX02.selected_grid_h2 h2).trans (selected_grid_cover G h)

def selected_grid_providers (h : GridCover selectedFamilies.hecke (grandGridFamily G))
    (h2 : WX02.GridMatches selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies :=
  WX02.selected_grid_providers (selected_grid_cover G h) h2 h3

theorem selected_grid_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h : GridCover selectedFamilies.hecke (grandGridFamily G))
    (h2 : WX02.GridMatches selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  WX02.selected_grid_root (selected_grid_cover G h) h2 h3 h4 h5 h6 h7

end Selected

#print axioms GrandValues.ofAdapter
#print axioms selected_grid_iff_cover
#print axioms selected_eventual_grid_iff_cover
#print axioms selected_grid_cover
#print axioms selected_grid_dedekind_cover
#print axioms selected_grid_providers
#print axioms selected_grid_root

end Secondgen.Admission.OddURH.WX01

end
