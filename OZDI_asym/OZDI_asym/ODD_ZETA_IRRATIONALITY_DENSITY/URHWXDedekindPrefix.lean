import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindEnumeration
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindEuler
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.DiscreteSubset

/-!
# WX-02. One growing prefix for the full literal carrier

Use the first n + 1 represented functions and box n. The product is
only an analytic test function. Each of its strip zeros belongs to an
actual factor. Every literal strip zero persists in all late products
and belongs to all late boxes, independently of the selected family.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Prefix

open Filter NumberField TheEndOfRH
open scoped Topology Classical

def source (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range (n + 1), (entry j).val z

theorem source_zero {n : ℕ} {z : ℂ} :
    source n z = 0 ↔ ∃ j ≤ n, (entry j).val z = 0 := by
  simp only [source, Finset.prod_eq_zero_iff, Finset.mem_range, Nat.lt_succ_iff]

theorem source_regular (n : ℕ) :
    DifferentiableOn ℂ (source n) ({1}ᶜ : Set ℂ) := by
  unfold source
  exact DifferentiableOn.fun_finsetProd fun j _ => literal_holomorphic (entry j)

theorem source_analytic (n : ℕ) : AnalyticOnNhd ℂ (source n) Grid.strip :=
  ((source_regular n).mono (show Grid.strip ⊆ ({1}ᶜ : Set ℂ) from
    fun _ hs => strip_avoids_pole hs)).analyticOnNhd Grid.strip_open

theorem source_two (n : ℕ) : source n 2 ≠ 0 := by
  intro hz
  obtain ⟨j, _, hj⟩ := source_zero.mp hz
  obtain ⟨K, f, nf, D, he⟩ := (entry j).property
  let _ : Field K := f
  let _ : NumberField K := nf
  have hr : 1 < (2 : ℂ).re := by norm_num
  rw [← he, D.euler_agreement _ hr] at hj
  exact zeta_ne_zero K hr hj

/-- This applies also at repeated zeros of different entries. -/
theorem source_germ (n : ℕ) {z : ℂ} (hz : z ∈ Grid.strip) :
    ¬ ∀ᶠ w in 𝓝 z, source n w = 0 := by
  intro he
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have ha := (source_regular n).analyticOnNhd isOpen_compl_singleton
  have heq : Set.EqOn (source n) 0 ({1}ᶜ : Set ℂ) :=
    ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (strip_avoids_pole hz) he
  exact source_two n (heq (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num))

theorem source_nonzero (n : ℕ) : ∃ z ∈ Grid.strip, source n z ≠ 0 := by
  by_contra hn
  have hm : (1 : ℂ) / 2 ∈ Grid.strip := by norm_num [Grid.strip, InCriticalStrip]
  apply source_germ n hm
  filter_upwards [Grid.strip_open.mem_nhds hm] with z hz
  by_contra h
  exact hn ⟨z, hz, h⟩

theorem finite_zeros (n : ℕ) {K : Set ℂ} (hc : IsCompact K) (hs : K ⊆ Grid.strip) :
    {z ∈ K | source n z = 0}.Finite := by
  have hp : IsPreconnected Grid.strip :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hn : ¬ Set.EqOn (source n) 0 Grid.strip := by
    obtain ⟨z, hz, hne⟩ := source_nonzero n
    exact fun h => hne (h hz)
  have he : ∀ᶠ z in codiscreteWithin Grid.strip, source n z ≠ 0 :=
    ((source_analytic n).eqOn_zero_or_eventually_ne_zero_of_preconnected hp).resolve_left hn
  have hu : {z | source n z ≠ 0} ∈ codiscreteWithin K :=
    he.filter_mono (codiscreteWithin_mono hs)
  apply (hc.finite_sdiff_of_mem_codiscreteWithin hu).subset
  exact fun _ hz => ⟨hz.1, fun h => h hz.2⟩

theorem eventually_box {z : ℂ} (hs : InCriticalStrip z) :
    ∀ᶠ n : ℕ in atTop, z ∈ Grid.box n := by
  obtain ⟨k, hk, hx⟩ := Grid.mem_box hs
  change z.re ∈ Set.Icc (1 / (k : ℝ)) (1 - 1 / (k : ℝ)) ∧ z.im ∈ Set.Icc (-(k : ℝ)) k at hx
  filter_upwards [eventually_ge_atTop k] with n hn
  have hle : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hd := one_div_le_one_div_of_le (Nat.cast_pos.mpr (show 0 < k by omega)) hle
  change z.re ∈ Set.Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ)) ∧ z.im ∈ Set.Icc (-(n : ℝ)) n
  exact ⟨⟨hd.trans hx.1.1, hx.1.2.trans (sub_le_sub_left hd 1)⟩,
    ⟨(neg_le_neg hle).trans hx.2.1, hx.2.2.trans hle⟩⟩

theorem persists {d : LiteralDedekindValue} {z : ℂ} (hs : InCriticalStrip z)
    (hz : d.val z = 0) : ∀ᶠ n : ℕ in atTop, z ∈ Grid.box n ∧ source n z = 0 := by
  obtain ⟨j, hj⟩ := entry_spec d
  filter_upwards [eventually_box hs, eventually_ge_atTop j] with n hbox hn
  exact ⟨hbox, source_zero.mpr ⟨j, hn, (hj (strip_avoids_pole hs)).trans hz⟩⟩

variable {H : StripLFamily}

def Hit (H : StripLFamily) (n : ℕ) : Prop :=
  ∀ z ∈ Grid.box n, source n z = 0 → ∃ L : H.Object, H.value L z = 0

theorem of_hits (h : ∃ᶠ n : ℕ in atTop, Hit H n) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked := by
  intro d z hz
  change LiteralDedekindValue at d
  change InCriticalStrip z ∧ d.val z = 0 at hz
  obtain ⟨n, hn, hbox, hzero⟩ := (h.and_eventually (persists (d := d) hz.1 hz.2)).exists
  obtain ⟨L, hL⟩ := hn z hbox hzero
  exact ⟨L, hz.1, hL⟩

theorem cover_at (h : ZeroCover (dedekindMarked literalDedekindFamily) H.marked)
    {n : ℕ} {z : ℂ} (hs : InCriticalStrip z) (hz : source n z = 0) :
    ∃ L : H.Object, H.value L z = 0 := by
  obtain ⟨j, _, hj⟩ := source_zero.mp hz
  obtain ⟨L, _, hL⟩ := h (entry j) z ⟨hs, hj⟩
  exact ⟨L, hL⟩

/-- One finite set of actual labels for all the first n + 1 entries.
No field or cyclotomic remainder input occurs in this test. -/
def Grids (H : StripLFamily) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ hn : 3 ≤ n, Grid.Frequent (source n) H (Grid.boxMesh n hn)

theorem grids_iff (H : StripLFamily) :
    Grids H ↔ ZeroCover (dedekindMarked literalDedekindFamily) H.marked := by
  constructor
  · intro h
    unfold Grids at h
    refine of_hits (h.mono ?_)
    rintro n ⟨hn, ht⟩ z hz he
    have hs := Grid.box_subset hn hz
    exact ht.witness (Grid.box_subset hn) hz ((source_analytic n) z hs).differentiableAt he
  · intro h
    unfold Grids
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hu : Grid.UniformOn (source n) H (Grid.box n) :=
      Grid.uniform_of_cover (Grid.compact_box n) (Grid.box_subset hn) (source_analytic n)
        (source_nonzero n) (fun _ hz he => cover_at h (Grid.box_subset hn hz) he)
    exact ⟨hn, (hu.eventual (Grid.boxMesh n hn)).frequent⟩

#print axioms source_germ
#print axioms finite_zeros
#print axioms persists
#print axioms grids_iff

end Secondgen.Admission.OddURH.WX02.Prefix

end
