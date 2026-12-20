import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Taylor
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Recovery
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Selected

/-!
# WX-05. Compact recovery from the pole-cleared Euler continuation

The finite prime statistic uses no continuation as input. For an
EulerMatch the estimates for it now follow from the Euler identity
and analyticity. The full reading still requires its own disk limit.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter Metric LanglandsAssembly MeasureTheory TheEndOfRH
open scoped Topology

variable {H : StripLFamily} {m : H.Object}

namespace EulerMatch

variable (A : EulerMatch H m)

theorem local_values {z : ℂ} (hz : 0 < z.re) :
    ∃ r C q : ℝ, 0 < r ∧ 0 ≤ q ∧ q < 1 ∧
      (∀ s ∈ ball z r, 0 < s.re) ∧
      ∀ᶠ X in atTop, ∀ s ∈ ball z r, ‖A.data.approx X s - A.U s‖ ≤ C * q^degree X := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (disk_lt hz)
  obtain ⟨C, q, _, hq, hq', hx⟩ := A.disk_error ((norm_nonneg _).trans_lt hρ) hρ'
  have hn : ∀ᶠ s in 𝓝 z, 0 < s.re ∧ ‖diskCoord s‖ < ρ :=
    ((Complex.continuous_re.tendsto z).eventually (lt_mem_nhds hz)).and
      ((disk_diff hz).continuousAt.norm.tendsto.eventually (gt_mem_nhds hρ))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, C, q, hr, hq, hq', fun _ h => (hs h).1, ?_⟩
  filter_upwards [hx] with X hX
  intro s h
  have he := hX (diskCoord s) (hs h).2.le
  rw [diskValue, halfPlane_disk (hs h).1] at he
  exact he

theorem geometricJets : A.GeometricJets := by
  intro t
  let z := axisPoint t
  have hz : 0 < z.re := (axis_mem t).1
  obtain ⟨r, C, q, hr, hq, hq', hpos, hx⟩ := A.local_values hz
  let b := r/2
  have hb : 0 < b := half_pos hr
  have hf : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ 𝓝 z) atTop := tendsto_fst
  have hg : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  refine ⟨C + C/b, q, hq, hq', ?_⟩
  filter_upwards [hf.eventually hx, hg.eventually (ball_mem_nhds z hb)] with p hX hp
  have hsmall : b + dist p.2 z < r := by
    have hh : dist p.2 z < r/2 := Metric.mem_ball.mp hp
    change r/2 + dist p.2 z < r
    linarith
  have hsub : closedBall p.2 b ⊆ ball z r := closedBall_subset_ball' hsmall
  have hin := hsub (mem_closedBall_self hb.le)
  have he : DifferentiableOn ℂ (A.data.approx p.1 - A.U) (ball z r) := by
    intro s hs
    have hs' := hpos s hs
    exact ((A.data.approx_diff p.1 hs').sub
      (A.analytic s hs').differentiableAt).differentiableWithinAt
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := C * q ^ degree p.1) hb
    (he.diffContOnCl_ball hsub) (fun s hs => hX s (hsub (sphere_subset_closedBall hs)))
  rw [deriv_sub (A.data.approx_diff p.1 (hpos _ hin))
    (A.analytic _ (hpos _ hin)).differentiableAt] at hd
  refine (add_le_add (hX _ hin) hd).trans_eq ?_
  ring

/-- Equation (5) for every continuous compactly supported real test. -/
theorem all_compact (φ : TestFunction) :
    Tendsto (fun X => A.data.statistic X φ) atTop (𝓝 (∫ p, traceTest φ p ∂divisor H m)) :=
  A.trace_limit A.geometricJets φ

/-- The form of (5) expected by the odd readout. -/
theorem compact_recovery : CompactRecovery H m A.data.statistic := by
  intro j N
  rw [test_sum H m j N, ← (trace_integral H m (oddTest_fits j N)).2]
  exact A.all_compact (oddTest j N)

end EulerMatch

def Model.ofEuler (C : Completion H m) (A : EulerMatch H m)
    (hd : C.DiskLimit) : Model H m :=
  ⟨C, A, hd, A.compact_recovery⟩

/-- The outstanding data on each object with a strip zero. -/
structure Realization (H : StripLFamily) (m : H.Object) where
  completed : Completion H m
  arithmetic : EulerMatch H m
  disks : completed.DiskLimit

def Realization.model (R : Realization H m) : Model H m :=
  Model.ofEuler R.completed R.arithmetic R.disks

def ResidualRealizations :=
  ∀ m : Motivic.Object, Nonempty (Mark Motivic m) → Realization Motivic m

def supplyOfEuler (R : ResidualRealizations) : ResidualModels :=
  fun m hm => (R m hm).model

def selected_readout_of_euler (R : ResidualRealizations) :
    ∀ m, AxisReadout (Motivic.marked.nontrivialZero m) (bM m)
      (fM (supplyOfEuler R) m) (aM (supplyOfEuler R) m) :=
  selected_motivic_readout (supplyOfEuler R)

end Secondgen.Admission.OddURH.WX05

end
