import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXImage
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# WX-05. The counting measure of the selected strip values

The hypotheses of StripLFamily already suffice for countability, positive
finite orders, exact singleton masses and support. The atom field for
this measure is equivalent to reflection of left-hand abscissae.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter MeasureTheory TheEndOfRH
open scoped ENNReal Topology

abbrev strip : Set ℂ := {s | InCriticalStrip s}

theorem strip_open : IsOpen strip :=
  (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage Complex.continuous_re

theorem strip_preconnected : IsPreconnected strip :=
  ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected

variable (H : StripLFamily) (m : H.Object)

/-- Distinct zeros index the sum. Orders are the weights. -/
abbrev Mark := {s : ℂ // H.marked.nontrivialZero m s}

theorem strip_analytic : AnalyticOnNhd ℂ (H.value m) strip :=
  (H.holomorphic m).analyticOnNhd strip_open

theorem mark_countable : Countable (Mark H m) := by
  obtain ⟨z, hz, hn⟩ := H.nonzero m
  have hc : IsConnected strip := ⟨⟨z, hz⟩, strip_preconnected⟩
  let S : Set ℂ := {s | H.value m s = 0}
  have hd : IsDiscrete (S ∩ strip) :=
    isDiscrete_of_codiscreteWithin (s := S) (U := strip)
      ((strip_analytic H m).preimage_zero_mem_codiscreteWithin hn hz hc)
  have he : (S ∩ strip).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd
  have hsub : {s : ℂ | H.marked.nontrivialZero m s} ⊆ S ∩ strip :=
    fun _ hs => ⟨hs.2, hs.1⟩
  exact (he.mono hsub).to_subtype

def multiplicity (s : Mark H m) : ℕ := analyticOrderNatAt (H.value m) s.val

theorem multiplicity_pos (s : Mark H m) : 0 < multiplicity H m s := by
  obtain ⟨z, hz, hn⟩ := H.nonzero m
  have ha := strip_analytic H m
  have h0 := (ha z hz).analyticOrderAt_eq_zero.mpr hn
  have hz' : analyticOrderAt (H.value m) z ≠ ⊤ := by simp [h0]
  have hf := ha.analyticOrderAt_ne_top_of_isPreconnected strip_preconnected hz
    s.property.1 hz'
  exact ENat.toNat_pos ((ha _ s.property.1).analyticOrderAt_ne_zero.mpr s.property.2) hf

def point (s : ℂ) : ℝ × ℝ := (s.re - 1/2, s.im)

theorem point_injective : Function.Injective point := by
  intro s t h
  have hx : s.re - 1/2 = t.re - 1/2 := congrArg Prod.fst h
  exact Complex.ext (by linarith) (congrArg Prod.snd h)

/-- The same measure is used for all anchors and all test radii. -/
def divisor : Measure (ℝ × ℝ) :=
  Measure.sum fun s : Mark H m =>
    (multiplicity H m s : ℝ≥0∞) • Measure.dirac (point s.val)

theorem singleton_mass (s : Mark H m) :
    divisor H m {point s.val} = (multiplicity H m s : ℝ≥0∞) := by
  classical
  rw [divisor, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single s]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul,
      mul_one]
  · intro t hts
    have hn : point t.val ∉ ({point s.val} : Set (ℝ × ℝ)) :=
      fun h => hts (Subtype.ext (point_injective (Set.mem_singleton_iff.mp h)))
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hn, smul_zero]

theorem real_mass (s : Mark H m) : 1 ≤ (divisor H m).real {point s.val} := by
  rw [measureReal_def, singleton_mass, ENNReal.toReal_natCast]
  have h : 1 ≤ multiplicity H m s := multiplicity_pos H m s
  exact_mod_cast h

theorem supported_points :
    ∀ᵐ p ∂divisor H m, ∃ s : Mark H m, p = point s.val := by
  let _ : Countable (Mark H m) := mark_countable H m
  rw [divisor, Measure.ae_sum_iff]
  intro s
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact ⟨s, rfl⟩

theorem supported :
    ∀ᵐ p ∂divisor H m, ∃ s, H.marked.nontrivialZero m s ∧ p.1 = s.re - 1/2 := by
  filter_upwards [supported_points H m] with p hp
  obtain ⟨s, rfl⟩ := hp
  exact ⟨s.val, s.property, rfl⟩

def HasAtoms : Prop :=
  ∀ s, H.marked.nontrivialZero m s → s.re ≠ 1/2 →
    ∃ y : ℝ, 1 ≤ (divisor H m).real {(|s.re - 1/2|, y)}

theorem atoms_iff : HasAtoms H m ↔ ReflectLeft (H.marked.nontrivialZero m) := by
  constructor
  · intro h s hs hl
    obtain ⟨y, hy⟩ := h s hs hl.ne
    let p : ℝ × ℝ := (|s.re - 1/2|, y)
    have hw : ∃ t, H.marked.nontrivialZero m t ∧ p.1 = t.re - 1/2 := by
      by_contra hn
      have hz : divisor H m {p} = 0 := by
        apply measure_mono_null _ (ae_iff.mp (supported H m))
        exact Set.singleton_subset_iff.mpr hn
      change 1 ≤ (divisor H m).real {p} at hy
      rw [measureReal_def, hz, ENNReal.toReal_zero] at hy
      exact zero_lt_one.not_ge hy
    obtain ⟨t, ht, he⟩ := hw
    change |s.re - 1/2| = t.re - 1/2 at he
    rw [abs_of_neg (sub_neg.mpr hl)] at he
    exact ⟨t, ht, by linarith⟩
  · intro reflect s hs _
    by_cases hl : s.re < 1/2
    · obtain ⟨t, ht, he⟩ := reflect s hs hl
      refine ⟨t.im, ?_⟩
      have hx : |s.re - 1/2| = t.re - 1/2 := by
        rw [abs_of_neg (sub_neg.mpr hl)]
        linarith
      rw [hx]
      exact real_mass H m ⟨t, ht⟩
    · refine ⟨s.im, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hl))]
      exact real_mass H m ⟨s, hs⟩

end Secondgen.Admission.OddURH.WX05

end
