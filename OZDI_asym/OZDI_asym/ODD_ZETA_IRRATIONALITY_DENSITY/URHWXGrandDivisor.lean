import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXFirst
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Compactness.Lindelof

/-!
# WX-04 and WX-I04 for one centered completion

Use a functional equation on the same object. The reflection result needs
only a zero correspondence. For the stronger readout, construct the measure
from the actual analytic orders, with one index per distinct zero.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter MeasureTheory PoissonLelong
open scoped ENNReal

def mirror (z : ℂ) : ℂ := Complex.mk (-z.re) z.im

def uncenter (z : ℂ) : ℂ := Complex.mk (z.re + 1/2) z.im

@[simp] theorem center_uncenter (z : ℂ) : center (uncenter z) = z := by
  apply Complex.ext
  · exact add_sub_cancel_right z.re (1/2)
  · rfl

/-- The phase is constant, and conjugation brings the dual back to this object. -/
def FunctionalEquation (H : ℂ → ℂ) : Prop :=
  ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ z, H (mirror z) = ε * star (H z)

variable {Z : ℂ → Prop} {H : ℂ → ℂ}

theorem FunctionalEquation.reflect (fe : FunctionalEquation H) {z : ℂ} (hz : H z = 0) :
    H (mirror z) = 0 := by
  obtain ⟨_, _, eq⟩ := fe
  rw [eq, hz, star_zero, mul_zero]

theorem FunctionalEquation.reflectLeft_of_sides (fe : FunctionalEquation H)
    (left : ∀ s : ℂ, s.re < 1/2 → Z s → H (center s) = 0)
    (right : ∀ t : ℂ, 1/2 < t.re → H (center t) = 0 → Z t) : ReflectLeft Z := by
  intro s hs hl
  have hr : (uncenter (mirror (center s))).re = 1 - s.re := by
    change -(s.re - 1/2) + 1/2 = 1 - s.re
    ring
  refine ⟨uncenter (mirror (center s)), right _ (by linarith) ?_, hr⟩
  rw [center_uncenter]
  exact fe.reflect (left s hl hs)

theorem FunctionalEquation.reflectLeft (fe : FunctionalEquation H)
    (marks : ∀ s, Z s ↔ H (center s) = 0) : ReflectLeft Z :=
  fe.reflectLeft_of_sides (fun s _ => (marks s).mp) (fun s _ => (marks s).mpr)

/-- If only extra left marks are present, each must share its abscissa
with a genuine completion zero. Its ordinate need not be the same. -/
theorem FunctionalEquation.reflectLeft_iff_extra (fe : FunctionalEquation H)
    (E : ℂ → Prop) (marks : ∀ s, Z s ↔ H (center s) = 0 ∨ E s)
    (left : ∀ s, E s → s.re < 1/2) :
    ReflectLeft Z ↔ ∀ s, E s → ∃ t, H (center t) = 0 ∧ t.re = s.re := by
  have reflected (s : ℂ) (hs : H (center s) = 0) :
      ∃ t, H (center t) = 0 ∧ t.re = 1 - s.re := by
    refine ⟨uncenter (mirror (center s)), ?_, ?_⟩
    · rw [center_uncenter]
      exact fe.reflect hs
    · change -(s.re - 1/2) + 1/2 = 1 - s.re
      ring
  constructor
  · intro h s hs
    obtain ⟨t, ht, he⟩ := h s ((marks s).mpr (.inr hs)) (left s hs)
    have hz : H (center t) = 0 :=
      ((marks t).mp ht).resolve_right (fun hE => by linarith [left t hE, left s hs])
    obtain ⟨u, hu, hr⟩ := reflected t hz
    exact ⟨u, hu, by linarith⟩
  · intro h s hs _
    have hex : ∃ t, H (center t) = 0 ∧ t.re = s.re := by
      rcases (marks s).mp hs with hz | he
      · exact ⟨s, hz, rfl⟩
      · exact h s he
    obtain ⟨t, ht, he⟩ := hex
    obtain ⟨u, hu, hr⟩ := reflected t ht
    exact ⟨u, (marks u).mpr (.inl hu), by linarith⟩

/-- The strip and both mark implications are explicit arithmetic inputs.
No measure, multiplicity, gap equation or line law occurs in this structure. -/
structure Completion (Z : ℂ → Prop) where
  H : ℂ → ℂ
  entire : Differentiable ℂ H
  normalized : H (5/2) = 1
  fe : FunctionalEquation H
  marks : ∀ s, Z s ↔ H (center s) = 0
  strip : ∀ z, H z = 0 → z.re ≤ 1/2

namespace Completion

variable (D : Completion Z)

include D in
theorem bound (s : ℂ) (hs : Z s) : s.re ≤ 1 := by
  have h : s.re - 1/2 ≤ 1/2 := D.strip _ ((D.marks s).mp hs)
  linarith

theorem anchor_ne : D.H (5/2) ≠ 0 := by
  rw [D.normalized]
  exact one_ne_zero

theorem order_pos (z : ℂ) : D.H z = 0 ↔ 0 < analyticOrderNatAt D.H z := by
  constructor
  · intro hz
    apply ENat.toNat_pos ((D.entire.analyticAt z).analyticOrderAt_ne_zero.mpr hz)
    intro ht
    have hh := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z D.entire.analyticAt).mp ht
    exact D.anchor_ne (congrFun hh (5/2))
  · intro h
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'

abbrev Root := {z : ℂ // D.H z = 0}

theorem countable : Countable D.Root := by
  have ha : AnalyticOnNhd ℂ D.H Set.univ := fun z _ => D.entire.analyticAt z
  have hc : {z : ℂ | D.H z = 0}ᶜ ∈ codiscrete ℂ :=
    ha.preimage_zero_mem_codiscrete D.anchor_ne
  change Set.Countable {z : ℂ | D.H z = 0}
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (compl_mem_codiscrete_iff.mp hc).2

def point (i : D.Root) : ℝ × ℝ := (i.val.re, i.val.im)

def mass (i : D.Root) : ℕ := analyticOrderNatAt D.H i.val

def divisor : Measure (ℝ × ℝ) :=
  Measure.sum fun i : D.Root => (D.mass i : ℝ≥0∞) • Measure.dirac (D.point i)

theorem point_eq (i : D.Root) (z : ℂ) : D.point i = (z.re, z.im) ↔ i.val = z := by
  constructor
  · intro h
    exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro h
    simp [point, h]

theorem singleton (z : ℂ) :
    D.divisor {(z.re, z.im)} = (analyticOrderNatAt D.H z : ℝ≥0∞) := by
  classical
  rw [divisor, Measure.sum_apply _ (measurableSet_singleton _)]
  by_cases hz : D.H z = 0
  · let i : D.Root := ⟨z, hz⟩
    rw [tsum_eq_single i]
    · have hp : D.point i ∈ ({(z.re, z.im)} : Set (ℝ × ℝ)) := rfl
      simp only [Measure.smul_apply, Measure.dirac_apply_of_mem hp, smul_eq_mul, mul_one,
        mass, i]
    · intro k hk
      have hp : D.point k ∉ ({(z.re, z.im)} : Set (ℝ × ℝ)) :=
        fun h => hk (Subtype.ext ((D.point_eq k z).mp h))
      rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hp, smul_zero]
  · have hm : analyticOrderNatAt D.H z = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hz ((D.order_pos z).mpr h))
    rw [hm, Nat.cast_zero]
    trans ∑' _ : D.Root, (0 : ℝ≥0∞)
    · apply tsum_congr
      intro k
      have hp : D.point k ∉ ({(z.re, z.im)} : Set (ℝ × ℝ)) := by
        intro h
        have he := (D.point_eq k z).mp h
        rw [← he] at hz
        exact hz k.property
      rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hp, smul_zero]
    · simp

theorem offzero :
    D.divisor {p : ℝ × ℝ | D.H (Complex.mk p.1 p.2) ≠ 0} = 0 := by
  let _ : Countable D.Root := D.countable
  rw [divisor, Measure.sum_apply_eq_zero]
  intro i
  have hp : D.point i ∉ {p : ℝ × ℝ | D.H (Complex.mk p.1 p.2) ≠ 0} :=
    fun h => h i.property
  rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hp, smul_zero]

def centered : CenteredDivisor Z where
  F := D.H
  divisor := D.divisor
  multiplicity := analyticOrderNatAt D.H
  atom_multiplicity := D.singleton
  multiplicity_exact := D.order_pos
  offzero_null := D.offzero
  reflected_zero := fun _ h => D.fe.reflect h
  zero_readout := fun s => (D.marks s).mp
  no_extra_zeros := by
    intro z hz
    exact ⟨uncenter z, (D.marks _).mpr (by rwa [center_uncenter]), (center_uncenter z).symm⟩

end Completion

end Secondgen.Admission.OddURH.GrandReadout

end
