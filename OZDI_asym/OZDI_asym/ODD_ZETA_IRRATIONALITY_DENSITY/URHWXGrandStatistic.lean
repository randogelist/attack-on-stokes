import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandSlope

/-!
# Comparing arithmetic statistics in the prescribed order of limits

For H-04 an error can survive the prime cutoff at each fixed radius.
Its limiting value must tend to zero with the radius. The stronger
comparison on every fixed test still suffices for compact recovery.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter LanglandsAssembly LanglandsAssembly.PLSIAxiomatic
open MeasureTheory
open scoped Topology

/-- Witness both limits. No conclusion is drawn from the value of a
totalized limit in the absence of convergence. -/
def Reads (P : ℕ → TestFunction → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ j, ∃ v : ℕ → ℝ, (∀ N, Tendsto (fun X => P X (oddTest j N)) atTop (𝓝 (v N))) ∧
    Tendsto v atTop (𝓝 (a j))

def OrderedMatch (P Q : ℕ → TestFunction → ℝ) : Prop :=
  ∀ j, ∃ d : ℕ → ℝ, (∀ N, Tendsto (fun X => P X (oddTest j N) - Q X (oddTest j N))
    atTop (𝓝 (d N))) ∧ Tendsto d atTop (𝓝 0)

variable {P Q : ℕ → TestFunction → ℝ} {a : ℕ → ℝ}

theorem Reads.eq (h : Reads P a) : arithmetic P = a := by
  funext j
  obtain ⟨v, hv, hl⟩ := h j
  have he : (fun N => limUnder atTop (fun X => P X (oddTest j N))) = v :=
    funext (fun N => (hv N).limUnder_eq)
  rw [arithmetic, he]
  exact hl.limUnder_eq

theorem OrderedMatch.of_tests (h : ∀ j N, Tendsto
    (fun X => P X (oddTest j N) - Q X (oddTest j N)) atTop (𝓝 0)) :
    OrderedMatch P Q :=
  fun j => ⟨fun _ => 0, h j, tendsto_const_nhds⟩

theorem orderedMatch_iff (hq : Reads Q a) : OrderedMatch P Q ↔ Reads P a := by
  constructor
  · intro hm j
    obtain ⟨d, hd, hd₀⟩ := hm j
    obtain ⟨v, hv, hv₀⟩ := hq j
    refine ⟨fun N => d N + v N, fun N => ?_, ?_⟩
    · simpa only [sub_add_cancel] using (hd N).add (hv N)
    · simpa only [zero_add] using hd₀.add hv₀
  · intro hp j
    obtain ⟨u, hu, hu₀⟩ := hp j
    obtain ⟨v, hv, hv₀⟩ := hq j
    refine ⟨fun N => u N - v N, fun N => (hu N).sub (hv N), ?_⟩
    simpa only [sub_self] using hu₀.sub hv₀

/-- Scope example for the unrestricted statistic type. A correction at
tests vanishing at 1 affects radius zero but disappears at larger radii. -/
def corrected (Q : ℕ → TestFunction → ℝ) (X : ℕ) (u : TestFunction) : ℝ :=
  Q X u + if u 1 = 0 then u 0 else 0

theorem corrected_ordered (Q : ℕ → TestFunction → ℝ) : OrderedMatch (corrected Q) Q := by
  intro j
  let d := fun N => if oddTest j N 1 = 0 then oddTest j N 0 else 0
  refine ⟨d, fun N => ?_, ?_⟩
  · simp only [corrected, add_sub_cancel_left]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hu : 0 < oddTest j N 1 := by
      have ht : 1 ≤ (N : ℝ) + 1 - |(1 : ℝ)| := by
        rw [abs_one, add_sub_cancel_right]
        exact_mod_cast hN
      change 0 < taper N 1 * criticalResolventWeight (oddAnchor j) 1
      rw [taper, min_eq_left (ht.trans (le_max_right _ _)), one_mul, criticalResolventWeight]
      have hb := oddAnchor_pos j
      positivity
    exact (if_neg hu.ne').symm

theorem corrected_fails_fixed (Q : ℕ → TestFunction → ℝ) :
    ¬ Tendsto (fun X => corrected Q X (oddTest 0 0) - Q X (oddTest 0 0)) atTop (𝓝 0) := by
  have he : oddTest 0 0 1 = 0 := by
    change taper 0 1 * criticalResolventWeight (oddAnchor 0) 1 = 0
    norm_num [taper]
  have hp : 0 < oddTest 0 0 0 := by
    change 0 < taper 0 0 * criticalResolventWeight (oddAnchor 0) 0
    norm_num [taper, criticalResolventWeight, oddAnchor]
  intro h
  simp only [corrected, if_pos he, add_sub_cancel_left] at h
  exact hp.ne (tendsto_nhds_unique h tendsto_const_nhds)

namespace Completed

variable {Z : ℂ → Prop} (A : Completed Z)

theorem statistic_reads (h : A.OrderBound) :
    Reads A.data.stat (fun j => ∑' i, A.completion.critical j i) := by
  obtain ⟨hf, hp⟩ := A.readings h
  exact fun j => ⟨fun N => ∑' i, A.completion.onAxis (oddTest j N) i,
    hp j, A.completion.test_limit hf j⟩

theorem match_iff (h : A.OrderBound) :
    OrderedMatch P A.data.stat ↔ Reads P (fun j => ∑' i, A.completion.critical j i) :=
  orderedMatch_iff (A.statistic_reads h)

theorem arithmetic_agrees (h : A.OrderBound) (hm : OrderedMatch P A.data.stat) :
    arithmetic P = arithmetic A.data.stat :=
  ((A.match_iff h).mp hm).eq.trans (A.statistic_reads h).eq.symm

/-- Both finite readings use the same cutoff X. The support N stays
fixed for the inner limit. There is no diagonal limit assumption. -/
theorem ordered_gap (h : A.OrderBound) (hm : OrderedMatch P A.data.stat) (j : ℕ) :
    ∃ d : ℕ → ℝ, (∀ N, Tendsto (fun X => A.finiteSlope j X - P X (oddTest j N))
      atTop (𝓝 (d N))) ∧ Tendsto d atTop
        (𝓝 (∫ p, axisKernel (oddAnchor j) p ∂A.completion.divisor)) := by
  obtain ⟨v, hv, hl⟩ := (A.match_iff h).mp hm j
  obtain ⟨hf, hp⟩ := A.readings h
  refine ⟨fun N => A.slope j - v N, fun N => (A.slope_limit j).sub (hv N), ?_⟩
  rw [← A.completion.gap hf hp j, A.full_eq, A.completion.arithmetic_eq hf hp j]
  exact hl.const_sub _

def model (h : A.OrderBound) : AxisReadout Z oddAnchor A.slope (arithmetic A.data.stat) := by
  rw [← A.full_eq]
  exact A.completion.readout (A.readings h).1 (A.readings h).2

def readout (h : A.OrderBound) (hm : OrderedMatch P A.data.stat) :
    AxisReadout Z oddAnchor A.slope (arithmetic P) := by
  rw [A.arithmetic_agrees h hm]
  exact A.model h

end Completed

end Secondgen.Admission.OddURH.GrandReadout

end
