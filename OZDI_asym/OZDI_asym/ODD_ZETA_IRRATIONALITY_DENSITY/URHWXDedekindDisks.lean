import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindPrefix
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindMoments
import Mathlib.Data.Set.Countable

/-!
# WX-02. A finite collection of circle tests for each growing box

Disk choices use only the analytic source and the box. A single finite
list of actual target labels is used on every disk of a successful
stage. The union of these lists can always be taken countable.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Prefix

open Filter Metric TheEndOfRH
open scoped Topology Classical

structure Disk (n : ℕ) where
  center : ℂ
  radius : ℝ
  pos : 0 < radius
  inside : closedBall center radius ⊆ Grid.strip
  boundary : ∀ z ∈ sphere center radius, source n z ≠ 0

variable {n : ℕ} {H : StripLFamily}

def Surrounds (U : Finset (Disk n)) : Prop :=
  Grid.box n ⊆ ⋃ b ∈ U, ball b.center b.radius

theorem finite_disks (hn : 3 ≤ n) : ∃ U : Finset (Disk n), Surrounds U := by
  refine (Grid.compact_box n).elim_finite_subcover
    (fun b : Disk n => ball b.center b.radius) (fun _ => isOpen_ball) ?_
  intro x hx
  have hs := Grid.box_subset hn hx
  have hs' : ∀ᶠ z in 𝓝 x, z ∈ Grid.strip := Grid.strip_open.mem_nhds hs
  have hi := ((source_analytic n) x hs).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (source_germ n hs)
  have he : ∀ᶠ z in 𝓝 x, z ∈ Grid.strip ∧ (z ≠ x → source n z ≠ 0) :=
    hs'.and (eventually_nhdsWithin_iff.mp hi)
  obtain ⟨R, hR, h⟩ := nhds_basis_closedBall.mem_iff.mp he
  have hD : closedBall x R ⊆ Grid.strip := fun _ hz => (h hz).1
  have hb : ∀ z ∈ sphere x R, source n z ≠ 0 := by
    intro z hz
    apply (h (sphere_subset_closedBall hz)).2
    intro heq
    have hh := mem_sphere.mp hz
    rw [heq, dist_self] at hh
    exact hR.ne hh
  exact Set.mem_iUnion.mpr ⟨⟨x, R, hR, hD, hb⟩, mem_ball_self hR⟩

/-- This choice is independent of every target family. -/
def disks (n : ℕ) (hn : 3 ≤ n) : Finset (Disk n) := (finite_disks hn).choose

theorem disks_cover (hn : 3 ≤ n) : Surrounds (disks n hn) :=
  (finite_disks hn).choose_spec

def target (H : StripLFamily) (B : Finset H.Object) (z : ℂ) : ℂ :=
  ∏ L ∈ B, H.value L z

theorem target_regular (B : Finset H.Object) : DifferentiableOn ℂ (target H B) Grid.strip := by
  unfold target
  exact DifferentiableOn.fun_finsetProd fun L _ => H.holomorphic L

def Tests (H : StripLFamily) (U : Finset (Disk n)) (B : Finset H.Object) : Prop :=
  ∀ b ∈ U, Circle.Pass (source n) (target H B) b.center b.radius

/-- Equivalence for any admissible disks. They can overlap and may
enclose zeros outside the box. -/
theorem tests_iff (H : StripLFamily) (U : Finset (Disk n)) (B : Finset H.Object) :
    Tests H U B ↔
      ∀ z ∈ (⋃ b ∈ U, closedBall b.center b.radius), source n z = 0 →
        ∃ L ∈ B, H.value L z = 0 := by
  have hd (b : Disk n) := Circle.pass_iff b.pos ((source_analytic n).mono b.inside)
    (fun _ hz => source_germ n (b.inside hz)) b.boundary
    (finite_zeros n (isCompact_closedBall b.center b.radius) b.inside)
    ((target_regular (H := H) B).mono b.inside)
  constructor
  · intro h z hz he
    obtain ⟨b, hb, hz'⟩ := Set.mem_iUnion₂.mp hz
    have ht := (hd b).mp (h b hb) z hz' he
    unfold target at ht
    exact Finset.prod_eq_zero_iff.mp ht
  · intro h b hb
    apply (hd b).mpr
    intro z hz he
    obtain ⟨L, hL, hv⟩ := h z (Set.mem_iUnion₂.mpr ⟨b, hb, hz⟩) he
    exact Finset.prod_eq_zero hL hv

theorem Tests.hit {U : Finset (Disk n)} {B : Finset H.Object}
    (ht : Tests H U B) (hu : Surrounds U) {z : ℂ} (hz : z ∈ Grid.box n)
    (he : source n z = 0) : ∃ L ∈ B, H.value L z = 0 := by
  obtain ⟨b, hb, h⟩ := Set.mem_iUnion₂.mp (hu hz)
  exact (tests_iff H U B).mp ht z
    (Set.mem_iUnion₂.mpr ⟨b, hb, ball_subset_closedBall h⟩) he

/-- Collect one actual label per distinct zero in the full union.
The image identifies any repetitions of a label. -/
theorem tests_of_cover (h : ZeroCover (dedekindMarked literalDedekindFamily) H.marked)
    (U : Finset (Disk n)) : ∃ B, Tests H U B := by
  let K := ⋃ b ∈ U, closedBall b.center b.radius
  have hc : IsCompact K := U.isCompact_biUnion (fun b _ => isCompact_closedBall b.center b.radius)
  have hs : K ⊆ Grid.strip := by
    intro z hz
    obtain ⟨b, _, hb⟩ := Set.mem_iUnion₂.mp hz
    exact b.inside hb
  obtain ⟨s, hmem⟩ := (finite_zeros n hc hs).exists_finset
  have hZ (z : ↥s) : z.val ∈ K ∧ source n z.val = 0 := (hmem z.val).mp z.property
  have hw (z : ↥s) : ∃ L : H.Object, H.value L z.val = 0 :=
    cover_at h (hs (hZ z).1) (hZ z).2
  choose L hL using hw
  refine ⟨s.attach.image L, (tests_iff _ _ _).mpr ?_⟩
  intro z hz he
  let w : ↥s := ⟨z, (hmem z).mpr ⟨hz, he⟩⟩
  exact ⟨L w, Finset.mem_image_of_mem L (Finset.mem_attach s w), hL w⟩

/-- Just one cofinal quantifier. Each stage uses finitely many exact
circle integrals. There is no mesh limit inside a successful stage. -/
def Moments (H : StripLFamily) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ hn : 3 ≤ n, ∃ B, Tests H (disks n hn) B

theorem moments_iff (H : StripLFamily) :
    Moments H ↔ ZeroCover (dedekindMarked literalDedekindFamily) H.marked := by
  constructor
  · intro h
    unfold Moments at h
    refine of_hits (h.mono ?_)
    rintro n ⟨hn, B, ht⟩ z hz he
    obtain ⟨L, _, hL⟩ := ht.hit (disks_cover hn) hz he
    exact ⟨L, hL⟩
  · intro h
    unfold Moments
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact ⟨hn, tests_of_cover h (disks n hn)⟩

theorem moments_iff_grids (H : StripLFamily) : Moments H ↔ Grids H :=
  (moments_iff H).trans (grids_iff H).symm

/-- The selected carrier need not be countable or even have a given
enumeration. A countable subset of actual labels suffices whenever
the cover holds. -/
theorem countable_iff (H : StripLFamily) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked ↔
      ∃ V : Set H.Object, V.Countable ∧ ∀ d : LiteralDedekindValue, ∀ z : ℂ,
        InCriticalStrip z → d.val z = 0 → ∃ L ∈ V, H.value L z = 0 := by
  constructor
  · intro h
    have ht (n : ℕ) : ∃ B : Finset H.Object, ∀ hn : 3 ≤ n, Tests H (disks n hn) B := by
      by_cases hn : 3 ≤ n
      · obtain ⟨B, hb⟩ := tests_of_cover h (disks n hn)
        exact ⟨B, fun _ => hb⟩
      · exact ⟨∅, fun h' => (hn h').elim⟩
    choose B hB using ht
    refine ⟨⋃ n, (B n : Set H.Object), Set.countable_iUnion (fun n => (B n).finite_toSet.countable),
      fun d z hs hz => ?_⟩
    obtain ⟨n, hn, hbox, he⟩ :=
      ((eventually_ge_atTop 3).and (persists (d := d) hs hz)).exists
    obtain ⟨L, hL, hzero⟩ := (hB n hn).hit (disks_cover hn) hbox he
    exact ⟨L, Set.mem_iUnion.mpr ⟨n, hL⟩, hzero⟩
  · rintro ⟨V, _, h⟩ d z hz
    obtain ⟨L, _, hL⟩ := h d z hz.1 hz.2
    exact ⟨L, hz.1, hL⟩

#print axioms finite_disks
#print axioms tests_iff
#print axioms moments_iff
#print axioms moments_iff_grids
#print axioms countable_iff

end Secondgen.Admission.OddURH.WX02.Prefix

end
